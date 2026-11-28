/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import ChallengeDefs
import Hudson.Basic

/-!
# Equatorial π-Rotation Averaging and Universal π-Rotation Orthogonality (Section 3.2)

This module proves:
1. `lemma_3_2_equatorial_pi_rotation_average`: for every positive integer spin `j ≥ 1`, every
   right-handed orthonormal basis `(e₁, e₂, n₀)` of `ℝ³`, and the Dicke `m = 0` projector
   `P = |j, 0; n₀⟩⟨j, 0; n₀|`,
   `(1 / (2π)) ∫_0^{2π} e^{-iπ (cos φ e₁ + sin φ e₂) · J} dφ = (-1)^j P`.
2. `proposition_3_3_universal_pi_rotation_orthogonality`: for every `j ∈ (1/2)ℕ` and every
   unit vector `|ψ⟩ ∈ ℋ_j`, `∃ a₀ ∈ S², ⟨ψ|e^{-iπ a₀ · J}|ψ⟩ = 0`.
-/

open scoped Matrix ComplexConjugate BigOperators

namespace Hudson

/-! ### 1. Standard Basis Vectors & SO(3) Frame Alignment -/

noncomputable def exS2 : Sphere2 :=
  ⟨mkVec3 1 0 0, by
    have hsq : ‖mkVec3 1 0 0‖ ^ 2 = 1 := by rw [norm_sq_vec3]; norm_num [mkVec3]
    nlinarith [norm_nonneg (mkVec3 1 0 0)]⟩

noncomputable def eyS2 : Sphere2 :=
  ⟨mkVec3 0 1 0, by
    have hsq : ‖mkVec3 0 1 0‖ ^ 2 = 1 := by rw [norm_sq_vec3]; norm_num [mkVec3]
    nlinarith [norm_nonneg (mkVec3 0 1 0)]⟩

lemma rodriguesVec_dot3 (a : Sphere2) (θ : ℝ) (u v : Vec3) :
    dot3 (rodriguesVec a θ u) (rodriguesVec a θ v) = dot3 u v := by
  have ha : a.1 0 ^ 2 + a.1 1 ^ 2 + a.1 2 ^ 2 = 1 := by
    have := norm_sq_vec3 a.1; rw [a.2, one_pow] at this; exact this.symm
  have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  simp only [rodriguesVec, cross3, dot3, mkVec3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  change
    (Real.cos θ * u 0 + Real.sin θ * (a.1 1 * u 2 - a.1 2 * u 1) +
        (1 - Real.cos θ) * (a.1 0 * u 0 + a.1 1 * u 1 + a.1 2 * u 2) * a.1 0) *
      (Real.cos θ * v 0 + Real.sin θ * (a.1 1 * v 2 - a.1 2 * v 1) +
        (1 - Real.cos θ) * (a.1 0 * v 0 + a.1 1 * v 1 + a.1 2 * v 2) * a.1 0) +
    (Real.cos θ * u 1 + Real.sin θ * (a.1 2 * u 0 - a.1 0 * u 2) +
        (1 - Real.cos θ) * (a.1 0 * u 0 + a.1 1 * u 1 + a.1 2 * u 2) * a.1 1) *
      (Real.cos θ * v 1 + Real.sin θ * (a.1 2 * v 0 - a.1 0 * v 2) +
        (1 - Real.cos θ) * (a.1 0 * v 0 + a.1 1 * v 1 + a.1 2 * v 2) * a.1 1) +
    (Real.cos θ * u 2 + Real.sin θ * (a.1 0 * u 1 - a.1 1 * u 0) +
        (1 - Real.cos θ) * (a.1 0 * u 0 + a.1 1 * u 1 + a.1 2 * u 2) * a.1 2) *
      (Real.cos θ * v 2 + Real.sin θ * (a.1 0 * v 1 - a.1 1 * v 0) +
        (1 - Real.cos θ) * (a.1 0 * v 0 + a.1 1 * v 1 + a.1 2 * v 2) * a.1 2) =
    u 0 * v 0 + u 1 * v 1 + u 2 * v 2
  linear_combination
    (Real.sin θ ^ 2 * (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) +
      (1 - Real.cos θ) ^ 2 * (a.1 0 * u 0 + a.1 1 * u 1 + a.1 2 * u 2) *
        (a.1 0 * v 0 + a.1 1 * v 1 + a.1 2 * v 2)) * ha +
    ((u 0 * v 0 + u 1 * v 1 + u 2 * v 2) -
      (a.1 0 * u 0 + a.1 1 * u 1 + a.1 2 * u 2) *
        (a.1 0 * v 0 + a.1 1 * v 1 + a.1 2 * v 2)) * hsc

lemma rodriguesVec_cross3 (a : Sphere2) (θ : ℝ) (u v : Vec3) :
    cross3 (rodriguesVec a θ u) (rodriguesVec a θ v) = rodriguesVec a θ (cross3 u v) := by
  have ha : a.1 0 ^ 2 + a.1 1 ^ 2 + a.1 2 ^ 2 = 1 := by
    have := norm_sq_vec3 a.1; rw [a.2, one_pow] at this; exact this.symm
  have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  set c := Real.cos θ
  set s := Real.sin θ
  ext i
  fin_cases i
  · simp only [rodriguesVec, cross3, dot3, mkVec3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination
      (-a.1 0 * a.1 1 * u 0 * v 2 + a.1 0 * a.1 1 * u 2 * v 0 + a.1 0 * a.1 2 * u 0 * v 1 -
        a.1 0 * a.1 2 * u 1 * v 0 - a.1 1 ^ 2 * u 1 * v 2 + a.1 1 ^ 2 * u 2 * v 1 -
        a.1 2 ^ 2 * u 1 * v 2 + a.1 2 ^ 2 * u 2 * v 1 + u 1 * v 2 - u 2 * v 1) * hsc +
      (-a.1 1 * c * s * u 0 * v 1 + a.1 1 * c * s * u 1 * v 0 + a.1 1 * s * u 0 * v 1 -
        a.1 1 * s * u 1 * v 0 - a.1 2 * c * s * u 0 * v 2 + a.1 2 * c * s * u 2 * v 0 +
        a.1 2 * s * u 0 * v 2 - a.1 2 * s * u 2 * v 0 + c * u 1 * v 2 - c * u 2 * v 1 +
        s ^ 2 * u 1 * v 2 - s ^ 2 * u 2 * v 1 - u 1 * v 2 + u 2 * v 1) * ha
  · simp only [rodriguesVec, cross3, dot3, mkVec3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination
      (a.1 0 ^ 2 * u 0 * v 2 - a.1 0 ^ 2 * u 2 * v 0 + a.1 0 * a.1 1 * u 1 * v 2 -
        a.1 0 * a.1 1 * u 2 * v 1 + a.1 1 * a.1 2 * u 0 * v 1 - a.1 1 * a.1 2 * u 1 * v 0 +
        a.1 2 ^ 2 * u 0 * v 2 - a.1 2 ^ 2 * u 2 * v 0 - u 0 * v 2 + u 2 * v 0) * hsc +
      (a.1 0 * c * s * u 0 * v 1 - a.1 0 * c * s * u 1 * v 0 - a.1 0 * s * u 0 * v 1 +
        a.1 0 * s * u 1 * v 0 - a.1 2 * c * s * u 1 * v 2 + a.1 2 * c * s * u 2 * v 1 +
        a.1 2 * s * u 1 * v 2 - a.1 2 * s * u 2 * v 1 - c * u 0 * v 2 + c * u 2 * v 0 -
        s ^ 2 * u 0 * v 2 + s ^ 2 * u 2 * v 0 + u 0 * v 2 - u 2 * v 0) * ha
  · simp only [rodriguesVec, cross3, dot3, mkVec3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination
      (-a.1 0 ^ 2 * u 0 * v 1 + a.1 0 ^ 2 * u 1 * v 0 + a.1 0 * a.1 2 * u 1 * v 2 -
        a.1 0 * a.1 2 * u 2 * v 1 - a.1 1 ^ 2 * u 0 * v 1 + a.1 1 ^ 2 * u 1 * v 0 -
        a.1 1 * a.1 2 * u 0 * v 2 + a.1 1 * a.1 2 * u 2 * v 0 + u 0 * v 1 - u 1 * v 0) * hsc +
      (a.1 0 * c * s * u 0 * v 2 - a.1 0 * c * s * u 2 * v 0 - a.1 0 * s * u 0 * v 2 +
        a.1 0 * s * u 2 * v 0 + a.1 1 * c * s * u 1 * v 2 - a.1 1 * c * s * u 2 * v 1 -
        a.1 1 * s * u 1 * v 2 + a.1 1 * s * u 2 * v 1 + c * u 0 * v 1 - c * u 1 * v 0 +
        s ^ 2 * u 0 * v 1 - s ^ 2 * u 1 * v 0 - u 0 * v 1 + u 1 * v 0) * ha

lemma onb_expand {f1 f2 f3 : Vec3} (honb : IsRightHandedONB f1 f2 f3) (v : Vec3) :
    v = dot3 v f1 • f1 + dot3 v f2 • f2 + dot3 v f3 • f3 := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![f1, f2, f3]
  have hM : M * Mᵀ = 1 := by
    have h1 : dot3 f1 f1 = 1 := by
      have := norm_sq_vec3 f1; rw [honb.1, one_pow] at this; unfold dot3; linarith
    have h2 : dot3 f2 f2 = 1 := by
      have := norm_sq_vec3 f2; rw [honb.2.1, one_pow] at this; unfold dot3; linarith
    have h3 : dot3 f3 f3 = 1 := by
      have := norm_sq_vec3 f3; rw [honb.2.2.1, one_pow] at this; unfold dot3; linarith
    have h12 := honb.2.2.2.1
    have h13 := honb.2.2.2.2.1
    have h23 := honb.2.2.2.2.2.1
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp only [M, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply,
        Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ↓reduceIte,
        show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
        show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
        show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide] <;>
      unfold dot3 at * <;> linarith
  have hMT : Mᵀ * M = 1 := mul_eq_one_comm.mp hM
  ext i
  have hi : ∑ k : Fin 3, (Mᵀ * M) i k * v k = v i := by
    rw [hMT]
    simp [Matrix.one_apply]
  rw [← hi]
  simp only [M, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, dot3]
  ring

/-- For any right-handed ONB `(e₁, e₂, n₀)`, there is a unitary rotation `U ∈ SU(2)` (product of
two `spinRot`s) mapping `(e_x, e_y, e_z) ↦ (e₁, e₂, n₀)` via conjugation of `spinDotJ`. -/
lemma exists_spinRot_onb (twoJ : ℕ) {e1 e2 : Vec3} {n0 : Sphere2}
    (honb : IsRightHandedONB e1 e2 n0.1) :
    ∃ U : SpinOp twoJ, U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
      U * spinDotJ twoJ exS2.1 * Uᴴ = spinDotJ twoJ e1 ∧
      U * spinDotJ twoJ eyS2.1 * Uᴴ = spinDotJ twoJ e2 ∧
      U * spinDotJ twoJ ezS2.1 * Uᴴ = spinDotJ twoJ n0.1 := by
  obtain ⟨b, θ, hbz⟩ := exists_rodrigues_ez_eq n0
  let f1 : Vec3 := rodriguesVec b θ exS2.1
  let f2 : Vec3 := rodriguesVec b θ eyS2.1
  have hf_onb : IsRightHandedONB f1 f2 n0.1 := by
    have hnorm : ∀ u : Sphere2, ‖rodriguesVec b θ u.1‖ = 1 := norm_rodriguesVec b θ
    refine ⟨hnorm exS2, hnorm eyS2, n0.2, ?_, ?_, ?_, ?_⟩
    · rw [rodriguesVec_dot3]; unfold dot3 exS2 eyS2 mkVec3; norm_num
    · rw [← hbz, rodriguesVec_dot3]; unfold dot3 exS2 ezS2 mkVec3; norm_num
    · rw [← hbz, rodriguesVec_dot3]; unfold dot3 eyS2 ezS2 mkVec3; norm_num
    · rw [← hbz, rodriguesVec_cross3]; congr 1
      ext i; fin_cases i <;> simp [cross3, exS2, eyS2, ezS2, mkVec3]
  have he1_exp := onb_expand hf_onb e1
  rw [honb.2.2.2.2.1, zero_smul, add_zero] at he1_exp
  set c : ℝ := dot3 e1 f1
  set s : ℝ := dot3 e1 f2
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    have h1 : ‖e1‖ ^ 2 = 1 := by rw [honb.1, one_pow]
    have h2 : dot3 e1 e1 = c ^ 2 + s ^ 2 := by
      conv_lhs => rw [he1_exp]
      have hf1 : dot3 f1 f1 = 1 := by
        have := norm_sq_vec3 f1; rw [hf_onb.1, one_pow] at this; unfold dot3; linarith
      have hf2 : dot3 f2 f2 = 1 := by
        have := norm_sq_vec3 f2; rw [hf_onb.2.1, one_pow] at this; unfold dot3; linarith
      have hf12 := hf_onb.2.2.2.1
      unfold dot3 at *
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination c ^ 2 * hf1 + s ^ 2 * hf2 + 2 * c * s * hf12
    have h3 : dot3 e1 e1 = ‖e1‖ ^ 2 := by rw [norm_sq_vec3]; unfold dot3; ring
    linarith
  let z : ℂ := ⟨c, s⟩
  have hz_norm : ‖z‖ = 1 := by
    have hsq : ‖z‖ ^ 2 = 1 := by rw [Complex.sq_norm, Complex.normSq_apply]; dsimp [z]; nlinarith
    nlinarith [norm_nonneg z]
  have hz_ne : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hz_norm; norm_num at hz_norm
  let γ : ℝ := Complex.arg z
  have hcosγ : Real.cos γ = c := by simpa [hz_norm, z] using Complex.cos_arg hz_ne
  have hsinγ : Real.sin γ = s := by simpa [hz_norm, z] using Complex.sin_arg z
  have hcf1 : cross3 n0.1 f1 = f2 := by
    have h1 : cross3 (cross3 f1 f2) f1 = f2 := by
      have hf1 : dot3 f1 f1 = 1 := by
        have := norm_sq_vec3 f1; rw [hf_onb.1, one_pow] at this; unfold dot3; linarith
      have hf12 := hf_onb.2.2.2.1
      unfold dot3 at hf1 hf12
      ext i; fin_cases i
      · simp only [cross3, mkVec3, Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination f2 0 * hf1 - f1 0 * hf12
      · simp only [cross3, mkVec3, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination f2 1 * hf1 - f1 1 * hf12
      · simp only [cross3, mkVec3, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination f2 2 * hf1 - f1 2 * hf12
    rw [← hf_onb.2.2.2.2.2.2, h1]
  have hce1 : cross3 n0.1 e1 = e2 := by
    have h1 : cross3 (cross3 e1 e2) e1 = e2 := by
      have he1 : dot3 e1 e1 = 1 := by
        have := norm_sq_vec3 e1; rw [honb.1, one_pow] at this; unfold dot3; linarith
      have he12 := honb.2.2.2.1
      unfold dot3 at he1 he12
      ext i; fin_cases i
      · simp only [cross3, mkVec3, Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination e2 0 * he1 - e1 0 * he12
      · simp only [cross3, mkVec3, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination e2 1 * he1 - e1 1 * he12
      · simp only [cross3, mkVec3, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination e2 2 * he1 - e1 2 * he12
    rw [← honb.2.2.2.2.2.2, h1]
  have hcn0 : cross3 n0.1 n0.1 = 0 := by
    ext i; fin_cases i <;> simp [cross3, mkVec3] <;> ring
  have hrot_n0 : rodriguesVec n0 γ n0.1 = n0.1 := by
    unfold rodriguesVec
    have hdn : dot3 n0.1 n0.1 = 1 := by
      have := norm_sq_vec3 n0.1; rw [n0.2, one_pow] at this; unfold dot3; linarith
    rw [hcn0, smul_zero, add_zero, hdn, mul_one, ← add_smul]
    simp
  have hrot_f1 : rodriguesVec n0 γ f1 = e1 := by
    unfold rodriguesVec
    have hdot : dot3 n0.1 f1 = 0 := by
      have := hf_onb.2.2.2.2.1; unfold dot3 at *; linarith
    rw [hdot, mul_zero, zero_smul, add_zero, hcf1, hcosγ, hsinγ, ← he1_exp]
  have hrot_f2 : rodriguesVec n0 γ f2 = e2 := by
    have h1 : rodriguesVec n0 γ f2 = cross3 n0.1 e1 := by
      rw [← hrot_f1, ← hcf1, ← rodriguesVec_cross3, hrot_n0]
    rw [h1, hce1]
  let U1 := spinRot twoJ n0.1 γ
  let U2 := spinRot twoJ b.1 θ
  refine ⟨U1 * U2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U2,
      spinRot_mul_conjTranspose, Matrix.one_mul, spinRot_mul_conjTranspose]
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U1ᴴ,
      spinRot_conjTranspose_mul, Matrix.one_mul, spinRot_conjTranspose_mul]
  · calc U1 * U2 * spinDotJ twoJ exS2.1 * (U1 * U2)ᴴ
        = U1 * (U2 * spinDotJ twoJ exS2.1 * U2ᴴ) * U1ᴴ := by
          rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = U1 * spinDotJ twoJ f1 * U1ᴴ := by rw [spinRot_conj_spinDotJ]
      _ = spinDotJ twoJ e1 := by rw [spinRot_conj_spinDotJ, hrot_f1]
  · calc U1 * U2 * spinDotJ twoJ eyS2.1 * (U1 * U2)ᴴ
        = U1 * (U2 * spinDotJ twoJ eyS2.1 * U2ᴴ) * U1ᴴ := by
          rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = U1 * spinDotJ twoJ f2 * U1ᴴ := by rw [spinRot_conj_spinDotJ]
      _ = spinDotJ twoJ e2 := by rw [spinRot_conj_spinDotJ, hrot_f2]
  · calc U1 * U2 * spinDotJ twoJ ezS2.1 * (U1 * U2)ᴴ
        = U1 * (U2 * spinDotJ twoJ ezS2.1 * U2ᴴ) * U1ᴴ := by
          rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = U1 * spinDotJ twoJ n0.1 * U1ᴴ := by rw [spinRot_conj_spinDotJ, hbz]
      _ = spinDotJ twoJ n0.1 := by rw [spinRot_conj_spinDotJ, hrot_n0]

/-! ### 2. Uniqueness of `IsDickeZeroProj` and Diagonal Trace Trick for `R_x(π)` -/

/-- The canonical `m = 0` Dicke projector `|j, 0⟩⟨j, 0|` along `e_z`. -/
def dickeZeroProjEz (j : ℕ) : SpinOp (2 * j) :=
  Matrix.of fun r c ↦ if r.val = j ∧ c.val = j then (1 : ℂ) else 0

lemma spinDotJ_ez_eq (twoJ : ℕ) : spinDotJ twoJ ezS2.1 = spinJz twoJ := by
  unfold spinDotJ ezS2 mkVec3
  ext r c
  simp [Matrix.add_apply, Matrix.smul_apply]

lemma isDickeZeroProj_ez_unique (j : ℕ) (Q : SpinOp (2 * j)) (hQ : IsDickeZeroProj j ezS2 Q) :
    Q = dickeZeroProjEz j := by
  have hJzQ : spinJz (2 * j) * Q = 0 := by
    rw [← spinDotJ_ez_eq (2 * j)]; exact hQ.2.2.2
  have hrow0 : ∀ r c : Fin (2 * j + 1), r.val ≠ j → Q r c = 0 := by
    intro r c hr
    have hrc := congr_fun (congr_fun hJzQ r) c
    simp only [spinJz, Matrix.diagonal_mul, Matrix.zero_apply, spinM] at hrc
    have hm : (((r.val : ℝ) - ((2 * j : ℕ) : ℝ) / 2 : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero]
      intro h0
      have hne : (r.val : ℝ) ≠ (j : ℝ) := by exact_mod_cast hr
      have hdiv : ((2 * j : ℕ) : ℝ) / 2 = (j : ℝ) := by push_cast; ring
      rw [hdiv] at h0
      exact hne (sub_eq_zero.mp h0)
    exact (mul_eq_zero.mp hrc).resolve_left hm
  have hcol0 : ∀ r c : Fin (2 * j + 1), c.val ≠ j → Q r c = 0 := by
    intro r c hc
    have hher := congr_fun (congr_fun hQ.1 r) c
    simp only [Matrix.conjTranspose_apply] at hher
    rw [← hher, hrow0 c r hc, star_zero]
  let jIdx : Fin (2 * j + 1) := ⟨j, by omega⟩
  have hjj : Q jIdx jIdx = 1 := by
    have htr := hQ.2.2.1
    rw [Matrix.trace, Finset.sum_eq_single jIdx] at htr
    · exact htr
    · intro k _ hk
      exact hrow0 k k (fun h ↦ hk (Fin.ext h))
    · intro h; exact absurd (Finset.mem_univ jIdx) h
  ext r c
  simp only [dickeZeroProjEz, Matrix.of_apply]
  split_ifs with h
  · have hr : r = jIdx := Fin.ext h.1
    have hc : c = jIdx := Fin.ext h.2
    rw [hr, hc, hjj]
  · by_cases hr : r.val = j
    · have hc : c.val ≠ j := fun hc ↦ h ⟨hr, hc⟩
      exact hcol0 r c hc
    · exact hrow0 r c hr

/-- Alternating sum `∑_{k=0}^{2j} (-1)^k = 1`. -/
lemma sum_neg_one_pow_two_mul (j : ℕ) :
    ∑ k : Fin (2 * j + 1), (-1 : ℂ) ^ k.val = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ (-1 : ℂ) ^ k)]
  induction j with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have h1 : (-1 : ℂ) ^ (2 * n + 1) = -1 := by
      rw [pow_succ, pow_mul]; norm_num
    have h2 : (-1 : ℂ) ^ (2 * n + 1 + 1) = 1 := by
      rw [show 2 * n + 1 + 1 = 2 * (n + 1) by omega, pow_mul]; norm_num
    rw [h1, h2]; ring

/-- Diagonal entries of `R_x(π)` for integer spin `j`: vanishes off `m = 0`, and equals `(-1)^j`
at `m = 0` (by `J_z R_x(π) = -R_x(π) J_z` and trace invariance `Tr(R_x(π)) = Tr(R_z(π)) = (-1)^j`). -/
lemma spinPiRot_ex_diag (j : ℕ) (r : Fin (2 * j + 1)) :
    spinPiRot (2 * j) exS2 r r = if r.val = j then (-1 : ℂ) ^ j else 0 := by
  have hanti : spinJz (2 * j) * spinPiRot (2 * j) exS2 =
      -(spinPiRot (2 * j) exS2 * spinJz (2 * j)) := by
    have hrod : rodriguesVec exS2 Real.pi ezS2.1 = -ezS2.1 := by
      ext i; fin_cases i <;> simp [rodriguesVec, cross3, dot3, exS2, ezS2, mkVec3]
    have hconj := spinRot_conj_spinDotJ (2 * j) exS2 Real.pi ezS2.1
    rw [hrod, spinDotJ_ez_eq] at hconj
    have hneg : spinDotJ (2 * j) (-ezS2.1) = -spinJz (2 * j) := by
      rw [← spinDotJ_ez_eq]
      unfold spinDotJ; ext a b; simp [Matrix.add_apply, Matrix.smul_apply]; ring
    rw [hneg] at hconj
    have hconj' : spinPiRot (2 * j) exS2 * spinJz (2 * j) * (spinPiRot (2 * j) exS2)ᴴ =
        -spinJz (2 * j) := hconj
    calc spinJz (2 * j) * spinPiRot (2 * j) exS2
        = (-(spinPiRot (2 * j) exS2 * spinJz (2 * j) * (spinPiRot (2 * j) exS2)ᴴ)) *
            spinPiRot (2 * j) exS2 := by
          have : spinJz (2 * j) = -(spinPiRot (2 * j) exS2 * spinJz (2 * j) *
              (spinPiRot (2 * j) exS2)ᴴ) := by rw [hconj', neg_neg]
          conv_lhs => rw [this]
      _ = -(spinPiRot (2 * j) exS2 * spinJz (2 * j) *
            ((spinPiRot (2 * j) exS2)ᴴ * spinPiRot (2 * j) exS2)) := by
          rw [Matrix.neg_mul, Matrix.mul_assoc]
      _ = -(spinPiRot (2 * j) exS2 * spinJz (2 * j)) := by
          unfold spinPiRot; rw [spinRot_conjTranspose_mul, Matrix.mul_one]
  have hoff : ∀ k : Fin (2 * j + 1), k.val ≠ j → spinPiRot (2 * j) exS2 k k = 0 := by
    intro k hk
    have hkk := congr_fun (congr_fun hanti k) k
    simp only [spinJz, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.neg_apply, spinM] at hkk
    have h2m : (2 : ℂ) * (((k.val : ℝ) - ((2 * j : ℕ) : ℝ) / 2 : ℝ) : ℂ) ≠ 0 := by
      refine mul_ne_zero two_ne_zero ?_
      rw [Complex.ofReal_ne_zero]
      intro h0
      have hne : (k.val : ℝ) ≠ (j : ℝ) := by exact_mod_cast hk
      have hdiv : ((2 * j : ℕ) : ℝ) / 2 = (j : ℝ) := by push_cast; ring
      rw [hdiv] at h0
      exact hne (sub_eq_zero.mp h0)
    have hmul0 : (2 : ℂ) * (((k.val : ℝ) - ((2 * j : ℕ) : ℝ) / 2 : ℝ) : ℂ) *
        spinPiRot (2 * j) exS2 k k = 0 := by linear_combination hkk
    exact (mul_eq_zero.mp hmul0).resolve_left h2m
  split_ifs with hr
  · let jIdx : Fin (2 * j + 1) := ⟨j, by omega⟩
    have hr_eq : r = jIdx := Fin.ext hr
    rw [hr_eq]
    have htr_eq : (spinPiRot (2 * j) exS2).trace = spinPiRot (2 * j) exS2 jIdx jIdx := by
      rw [Matrix.trace, Finset.sum_eq_single jIdx]
      · rfl
      · intro k _ hk; exact hoff k (fun h ↦ hk (Fin.ext h))
      · intro h; exact absurd (Finset.mem_univ jIdx) h
    rw [← htr_eq]
    obtain ⟨b, θ, hbx⟩ := exists_rodrigues_ez_eq exS2
    have hconj : spinRot (2 * j) b.1 θ * spinPiRot (2 * j) ezS2 * (spinRot (2 * j) b.1 θ)ᴴ =
        spinPiRot (2 * j) exS2 := by
      have h := exp_conj_of_unitary (A := ((-Complex.I * (Real.pi : ℂ)) • spinDotJ (2 * j) ezS2.1))
        (spinRot_mul_conjTranspose (2 * j) b.1 θ) (spinRot_conjTranspose_mul (2 * j) b.1 θ)
      change spinRot (2 * j) b.1 θ * NormedSpace.exp _ * (spinRot (2 * j) b.1 θ)ᴴ =
        NormedSpace.exp _
      rw [h]
      congr 1
      rw [mul_smul_comm, smul_mul_assoc, spinRot_conj_spinDotJ, hbx]
    rw [← hconj, Matrix.trace_mul_cycle, spinRot_conjTranspose_mul, Matrix.one_mul]
    have hdiag : spinPiRot (2 * j) ezS2 =
        Matrix.diagonal (fun k : Fin (2 * j + 1) ↦
          Complex.exp ((-Complex.I * (Real.pi : ℂ)) * (spinM (2 * j) k : ℂ))) := by
      unfold spinPiRot spinRot
      have h1 : (-Complex.I * (Real.pi : ℂ)) • spinDotJ (2 * j) ezS2.1 =
          Matrix.diagonal (fun k : Fin (2 * j + 1) ↦
            (-Complex.I * (Real.pi : ℂ)) * (spinM (2 * j) k : ℂ)) := by
        rw [spinDotJ_ez_eq]; ext a b
        simp only [Matrix.smul_apply, spinJz, Matrix.diagonal_apply, smul_eq_mul]
        split_ifs <;> simp
      rw [h1, exp_diagonal_complex]
    rw [hdiag, Matrix.trace_diagonal]
    have hterm : ∀ k : Fin (2 * j + 1),
        Complex.exp ((-Complex.I * (Real.pi : ℂ)) * (spinM (2 * j) k : ℂ)) =
          (-1 : ℂ) ^ j * (-1 : ℂ) ^ k.val := by
      intro k
      unfold spinM
      have hexp : (-Complex.I * (Real.pi : ℂ)) * (((k.val : ℝ) - ((2 * j : ℕ) : ℝ) / 2 : ℝ) : ℂ) =
          ((j : ℂ) * (Real.pi * Complex.I)) + ((k.val : ℂ) * (-(Real.pi * Complex.I))) := by
        push_cast; ring
      rw [hexp, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_nat_mul,
        Complex.exp_pi_mul_I, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
    simp_rw [hterm, ← Finset.mul_sum, sum_neg_one_pow_two_mul, mul_one]
  · exact hoff r hr

/-! ### 3. Proof of Lemma 3.2 (Equatorial π-Rotation Average Identity) -/

/-- Orthogonality of complex exponentials `e^{-i m φ}` on `[0, 2π]`. -/
lemma avg_exp_neg_int_mul_I (m : ℤ) :
    (1 / (2 * (Real.pi : ℂ))) *
      ∫ φ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) =
    if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, sub_zero, Complex.real_smul, ↓reduceIte]
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    push_cast; field_simp [hpi]
  · simp only [hm, ↓reduceIte]
    have hne : -Complex.I * (m : ℂ) ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Int.cast_ne_zero.mpr hm)
    have hderiv : ∀ φ : ℝ, HasDerivAt
        (fun s : ℝ ↦ Complex.exp (-Complex.I * (m : ℂ) * (s : ℂ)) / (-Complex.I * (m : ℂ)))
        (Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ))) φ := by
      intro φ
      have h1 : HasDerivAt (fun s : ℝ ↦ -Complex.I * (m : ℂ) * (s : ℂ))
          (-Complex.I * (m : ℂ)) φ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := φ)).const_mul (-Complex.I * (m : ℂ))
      have h2 := (h1.cexp).div_const (-Complex.I * (m : ℂ))
      convert h2 using 1
      rw [mul_div_cancel_right₀ _ hne]
    have hcont : Continuous (fun s : ℝ ↦ Complex.exp (-Complex.I * (m : ℂ) * (s : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun φ _ ↦ hderiv φ)
      (hcont.intervalIntegrable _ _)]
    have hexp2pi : Complex.exp (-Complex.I * (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [show -Complex.I * (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
          ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
    rw [hexp2pi, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, mul_zero]

/-- **Lemma 3.2 (Equatorial π-Rotation Average Identity)** (Section 3.2, Eq. (3.3), p. 10). -/
theorem lemma_3_2_equatorial_pi_rotation_average
    (j : ℕ) (hj : 1 ≤ j) (e1 e2 : Vec3) (n0 : Sphere2)
    (honb : IsRightHandedONB e1 e2 n0.1)
    (P : SpinOp (2 * j)) (hP : IsDickeZeroProj j n0 P) :
    ∀ r c : Fin (2 * j + 1),
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          spinRot (2 * j) (Real.cos φ • e1 + Real.sin φ • e2) Real.pi r c =
      ((-1 : ℂ) ^ j) * P r c := by
  obtain ⟨U, hU1, hU2, hUe1, hUe2, hUn0⟩ := exists_spinRot_onb (2 * j) honb
  let Q : SpinOp (2 * j) := Uᴴ * P * U
  have hQ_proj : IsDickeZeroProj j ezS2 Q := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hP.1, ← Matrix.mul_assoc]
    · calc Uᴴ * P * U * (Uᴴ * P * U)
          = Uᴴ * P * (U * Uᴴ) * P * U := by simp only [Matrix.mul_assoc]
        _ = Uᴴ * (P * P) * U := by rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Uᴴ * P * U := by rw [hP.2.1]
    · rw [Matrix.trace_mul_cycle, hU1, Matrix.one_mul, hP.2.2.1]
    · have hJz : spinDotJ (2 * j) ezS2.1 = Uᴴ * spinDotJ (2 * j) n0.1 * U := by
        calc spinDotJ (2 * j) ezS2.1
            = (Uᴴ * U) * spinDotJ (2 * j) ezS2.1 * (Uᴴ * U) := by
              rw [hU2, Matrix.one_mul, Matrix.mul_one]
          _ = Uᴴ * (U * spinDotJ (2 * j) ezS2.1 * Uᴴ) * U := by simp only [Matrix.mul_assoc]
          _ = Uᴴ * spinDotJ (2 * j) n0.1 * U := by rw [hUn0]
      rw [hJz]
      calc Uᴴ * spinDotJ (2 * j) n0.1 * U * (Uᴴ * P * U)
          = Uᴴ * spinDotJ (2 * j) n0.1 * (U * Uᴴ) * P * U := by simp only [Matrix.mul_assoc]
        _ = Uᴴ * (spinDotJ (2 * j) n0.1 * P) * U := by
            rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hP.2.2.2, Matrix.mul_zero, Matrix.zero_mul]
  have hQ_eq : Q = dickeZeroProjEz j := isDickeZeroProj_ez_unique j Q hQ_proj
  have hP_eq : P = U * dickeZeroProjEz j * Uᴴ := by
    rw [← hQ_eq]
    calc P = (U * Uᴴ) * P * (U * Uᴴ) := by rw [hU1, Matrix.one_mul, Matrix.mul_one]
      _ = U * (Uᴴ * P * U) * Uᴴ := by simp only [Matrix.mul_assoc]
  have hrot_eq : ∀ φ : ℝ,
      spinRot (2 * j) (Real.cos φ • e1 + Real.sin φ • e2) Real.pi =
        U * (spinRot (2 * j) ezS2.1 φ * spinPiRot (2 * j) exS2 *
          (spinRot (2 * j) ezS2.1 φ)ᴴ) * Uᴴ := by
    intro φ
    have hrod_ex : rodriguesVec ezS2 φ exS2.1 = Real.cos φ • exS2.1 + Real.sin φ • eyS2.1 := by
      ext i; fin_cases i <;> simp [rodriguesVec, cross3, dot3, exS2, eyS2, ezS2, mkVec3]
    have hinner : spinRot (2 * j) ezS2.1 φ * spinPiRot (2 * j) exS2 *
        (spinRot (2 * j) ezS2.1 φ)ᴴ =
        spinRot (2 * j) (Real.cos φ • exS2.1 + Real.sin φ • eyS2.1) Real.pi := by
      have h := exp_conj_of_unitary (A := ((-Complex.I * (Real.pi : ℂ)) • spinDotJ (2 * j) exS2.1))
        (spinRot_mul_conjTranspose (2 * j) ezS2.1 φ) (spinRot_conjTranspose_mul (2 * j) ezS2.1 φ)
      change spinRot (2 * j) ezS2.1 φ * NormedSpace.exp _ * (spinRot (2 * j) ezS2.1 φ)ᴴ =
        NormedSpace.exp _
      rw [h]
      congr 1
      rw [mul_smul_comm, smul_mul_assoc, spinRot_conj_spinDotJ, hrod_ex]
    rw [hinner]
    have h := exp_conj_of_unitary
      (A := ((-Complex.I * (Real.pi : ℂ)) • spinDotJ (2 * j) (Real.cos φ • exS2.1 + Real.sin φ • eyS2.1)))
      hU1 hU2
    change NormedSpace.exp _ = U * NormedSpace.exp _ * Uᴴ
    rw [h]
    congr 1
    rw [mul_smul_comm, smul_mul_assoc]
    congr 1
    have hlin : ∀ (a b : Vec3),
        spinDotJ (2 * j) (Real.cos φ • a + Real.sin φ • b) =
          (Real.cos φ : ℂ) • spinDotJ (2 * j) a + (Real.sin φ : ℂ) • spinDotJ (2 * j) b := by
      intro a b; unfold spinDotJ; ext x y
      simp only [Matrix.add_apply, Matrix.smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      push_cast; ring
    rw [hlin exS2.1 eyS2.1, hlin e1 e2, Matrix.mul_add, Matrix.add_mul,
      mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, hUe1, hUe2]
  have hdiag_ez : ∀ φ : ℝ, spinRot (2 * j) ezS2.1 φ =
      Matrix.diagonal (fun k : Fin (2 * j + 1) ↦
        Complex.exp (-Complex.I * (φ : ℂ) * (spinM (2 * j) k : ℂ))) := by
    intro φ
    unfold spinRot
    have h1 : (-Complex.I * (φ : ℂ)) • spinDotJ (2 * j) ezS2.1 =
        Matrix.diagonal (fun k : Fin (2 * j + 1) ↦
          -Complex.I * (φ : ℂ) * (spinM (2 * j) k : ℂ)) := by
      rw [spinDotJ_ez_eq]; ext a b
      simp only [Matrix.smul_apply, spinJz, Matrix.diagonal_apply, smul_eq_mul]
      split_ifs <;> simp
    rw [h1, exp_diagonal_complex]
  have hentry_inner : ∀ (φ : ℝ) (a b : Fin (2 * j + 1)),
      (spinRot (2 * j) ezS2.1 φ * spinPiRot (2 * j) exS2 * (spinRot (2 * j) ezS2.1 φ)ᴴ) a b =
        spinPiRot (2 * j) exS2 a b *
          Complex.exp (-Complex.I * (((a.val : ℤ) - (b.val : ℤ) : ℤ) : ℂ) * (φ : ℂ)) := by
    intro φ a b
    rw [spinRot_conjTranspose, hdiag_ez φ, hdiag_ez (-φ)]
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
    have hexp :
        Complex.exp (-Complex.I * (φ : ℂ) * (spinM (2 * j) a : ℂ)) *
          Complex.exp (-Complex.I * ((-φ : ℝ) : ℂ) * (spinM (2 * j) b : ℂ)) =
        Complex.exp (-Complex.I * (((a.val : ℤ) - (b.val : ℤ) : ℤ) : ℂ) * (φ : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1; unfold spinM; push_cast; ring
    calc Complex.exp (-Complex.I * (φ : ℂ) * (spinM (2 * j) a : ℂ)) *
            spinPiRot (2 * j) exS2 a b *
            Complex.exp (-Complex.I * ((-φ : ℝ) : ℂ) * (spinM (2 * j) b : ℂ))
        = spinPiRot (2 * j) exS2 a b *
            (Complex.exp (-Complex.I * (φ : ℂ) * (spinM (2 * j) a : ℂ)) *
              Complex.exp (-Complex.I * ((-φ : ℝ) : ℂ) * (spinM (2 * j) b : ℂ))) := by ring
      _ = spinPiRot (2 * j) exS2 a b *
            Complex.exp (-Complex.I * (((a.val : ℤ) - (b.val : ℤ) : ℤ) : ℂ) * (φ : ℂ)) := by
          rw [hexp]
  intro r c
  simp_rw [hrot_eq]
  have hmat_entry : ∀ φ : ℝ,
      (U * (spinRot (2 * j) ezS2.1 φ * spinPiRot (2 * j) exS2 *
          (spinRot (2 * j) ezS2.1 φ)ᴴ) * Uᴴ) r c =
        ∑ a : Fin (2 * j + 1), ∑ b : Fin (2 * j + 1),
          (U r a * spinPiRot (2 * j) exS2 a b * Uᴴ b c) *
            Complex.exp (-Complex.I * (((a.val : ℤ) - (b.val : ℤ) : ℤ) : ℂ) * (φ : ℂ)) := by
    intro φ
    let M : SpinOp (2 * j) :=
      spinRot (2 * j) ezS2.1 φ * spinPiRot (2 * j) exS2 * (spinRot (2 * j) ezS2.1 φ)ᴴ
    change (U * M * Uᴴ) r c = _
    simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    have hMab : M a b = spinPiRot (2 * j) exS2 a b *
        Complex.exp (-Complex.I * (((a.val : ℤ) - (b.val : ℤ) : ℤ) : ℂ) * (φ : ℂ)) :=
      hentry_inner φ a b
    rw [hMab]; ring
  simp_rw [hmat_entry]
  have hcont_term : ∀ a b : Fin (2 * j + 1),
      Continuous (fun φ : ℝ ↦
        (U r a * spinPiRot (2 * j) exS2 a b * Uᴴ b c) *
          Complex.exp (-Complex.I * (((a.val : ℤ) - (b.val : ℤ) : ℤ) : ℂ) * (φ : ℂ))) := by
    intro a b
    exact continuous_const.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  rw [intervalIntegral.integral_finset_sum fun a _ ↦
    (continuous_finset_sum _ fun b _ ↦ hcont_term a b).intervalIntegrable _ _]
  simp_rw [intervalIntegral.integral_finset_sum fun b _ ↦ (hcont_term _ b).intervalIntegrable _ _,
    intervalIntegral.integral_const_mul]
  rw [Finset.mul_sum]
  have hterm_avg : ∀ a : Fin (2 * j + 1),
      (1 / (2 * (Real.pi : ℂ))) *
        ∑ b : Fin (2 * j + 1),
          (U r a * spinPiRot (2 * j) exS2 a b * Uᴴ b c) *
            ∫ φ in (0 : ℝ)..(2 * Real.pi),
              Complex.exp (-Complex.I * (((a.val : ℤ) - (b.val : ℤ) : ℤ) : ℂ) * (φ : ℂ)) =
      ∑ b : Fin (2 * j + 1),
        (U r a * spinPiRot (2 * j) exS2 a b * Uᴴ b c) *
          (if (a.val : ℤ) - (b.val : ℤ) = 0 then (1 : ℂ) else 0) := by
    intro a
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← avg_exp_neg_int_mul_I ((a.val : ℤ) - (b.val : ℤ))]
    ring
  simp_rw [hterm_avg]
  rw [hP_eq]
  simp only [Matrix.mul_apply, dickeZeroProjEz, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hab : a = b
  · subst hab
    simp only [sub_self, ↓reduceIte, mul_one, spinPiRot_ex_diag]
    by_cases ha : a.val = j
    · simp only [ha, and_self, ↓reduceIte]; ring
    · simp [ha]
  · have hne : (a.val : ℤ) - (b.val : ℤ) ≠ 0 := by
      intro h; apply hab; ext; omega
    have hnot : ¬(a.val = j ∧ b.val = j) := fun ⟨ha, hb⟩ ↦ hab (Fin.ext (ha.trans hb.symm))
    simp [hne, hnot]

end Hudson
