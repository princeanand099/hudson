/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import ChallengeDefs
import Hudson.Basic

/-!
# Shared Rotation & Basis Helpers

Provides canonical unit basis vectors `exS2`, `eyS2` on `S²`, Rodrigues geometry identities
(`rodriguesVec_zero`, `rodriguesVec_dot3`, `rodriguesVec_cross3`), and `spinRot` adjoint/entry
derivative lemmas used across `Spin1NormalForm`, `PiRotationOrthog`, `SphericalHudson`,
`Quantitative`, `KernelsProp22`, and `Spin1Theorem`.
-/

open scoped Matrix BigOperators

namespace Hudson

/-- Canonical x-axis unit vector `e_x = (1, 0, 0) ∈ S²`. -/
noncomputable def exS2 : Sphere2 :=
  ⟨!₂[1, 0, 0], by
    have h := norm_sq_vec3 !₂[(1 : ℝ), 0, 0]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
    have hsq : ‖(!₂[(1 : ℝ), 0, 0] : Vec3)‖ ^ 2 = 1 := by linarith
    nlinarith [norm_nonneg (!₂[(1 : ℝ), 0, 0] : Vec3)]⟩

/-- Canonical y-axis unit vector `e_y = (0, 1, 0) ∈ S²`. -/
noncomputable def eyS2 : Sphere2 :=
  ⟨!₂[0, 1, 0], by
    have h := norm_sq_vec3 !₂[(0 : ℝ), 1, 0]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
    have hsq : ‖(!₂[(0 : ℝ), 1, 0] : Vec3)‖ ^ 2 = 1 := by linarith
    nlinarith [norm_nonneg (!₂[(0 : ℝ), 1, 0] : Vec3)]⟩

lemma rodriguesVec_zero (a : Sphere2) (v : Vec3) : rodriguesVec a 0 v = v := by
  ext i
  simp [rodriguesVec, Real.cos_zero, Real.sin_zero]

lemma rodriguesVec_dot3 (a : Sphere2) (θ : ℝ) (u v : Vec3) :
    dot3 (rodriguesVec a θ u) (rodriguesVec a θ v) = dot3 u v := by
  have ha : a.1 0 ^ 2 + a.1 1 ^ 2 + a.1 2 ^ 2 = 1 := by
    have := norm_sq_vec3 a.1; rw [a.2, one_pow] at this; exact this.symm
  have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  unfold dot3 rodriguesVec cross3 mkVec3
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination
    (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) * (hsc + Real.sin θ ^ 2 * ha - Real.sin θ ^ 2) +
    (a.1 0 * u 0 + a.1 1 * u 1 + a.1 2 * u 2) * (a.1 0 * v 0 + a.1 1 * v 1 + a.1 2 * v 2) *
      ((1 - Real.cos θ) ^ 2 * ha + (1 - Real.cos θ) ^ 2 + 2 * Real.cos θ * (1 - Real.cos θ) -
        (1 - Real.cos θ) ^ 2 - hsc + Real.cos θ ^ 2)

lemma rodriguesVec_cross3 (a : Sphere2) (θ : ℝ) (u v : Vec3) :
    cross3 (rodriguesVec a θ u) (rodriguesVec a θ v) = rodriguesVec a θ (cross3 u v) := by
  have ha : a.1 0 ^ 2 + a.1 1 ^ 2 + a.1 2 ^ 2 = 1 := by
    have := norm_sq_vec3 a.1; rw [a.2, one_pow] at this; exact this.symm
  have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  ext i
  fin_cases i <;>
  · unfold rodriguesVec cross3 dot3 mkVec3
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h0 : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith
    have ha0 : a.1 0 ^ 2 = 1 - a.1 1 ^ 2 - a.1 2 ^ 2 := by linarith
    ring_nf; rw [h0]; ring_nf; rw [ha0]; ring

lemma spinRot_neg_eq_conjTranspose (twoJ : ℕ) (a : Vec3) (θ : ℝ) :
    spinRot twoJ a (-θ) = (spinRot twoJ a θ)ᴴ :=
  (spinRot_conjTranspose twoJ a θ).symm

lemma hasDerivAt_spinRot_entry (twoJ : ℕ) (a : Vec3) (t : ℝ) (r c : Fin (twoJ + 1)) :
    HasDerivAt (fun s : ℝ ↦ spinRot twoJ a s r c)
      ((spinRot twoJ a t * ((-Complex.I) • spinDotJ twoJ a)) r c) t := by
  let evalRC : SpinOp twoJ →L[ℝ] ℂ :=
    { toLinearMap :=
        { toFun := fun M ↦ M r c
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      cont := continuous_apply_apply r c }
  have hd := hasDerivAt_spinRot twoJ a t
  rw [spinDotJ_commute_spinRot] at hd
  exact evalRC.hasFDerivAt.comp_hasDerivAt t hd

lemma hasDerivAt_spinRot_neg_entry (twoJ : ℕ) (a : Vec3) (t : ℝ) (r c : Fin (twoJ + 1)) :
    HasDerivAt (fun s : ℝ ↦ spinRot twoJ a (-s) r c)
      ((spinRot twoJ a (-t) * (Complex.I • spinDotJ twoJ a)) r c) t := by
  let evalRC : SpinOp twoJ →L[ℝ] ℂ :=
    { toLinearMap :=
        { toFun := fun M ↦ M r c
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      cont := continuous_apply_apply r c }
  have hd := hasDerivAt_spinRot_neg twoJ a t
  exact evalRC.hasFDerivAt.comp_hasDerivAt t hd

end Hudson
