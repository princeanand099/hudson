/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import ChallengeDefs
import Hudson.Basic
import Hudson.PiRotation

/-!
# Shared Rotation & Basis Helpers

Provides Rodrigues geometry identities (`rodriguesVec_zero`, `rodriguesVec_add`,
`rodriguesVec_dot3`, `rodriguesVec_cross3`) and `spinRot` adjoint/entry derivative lemmas
used across `Spin1NormalForm`, `PiRotationOrthog`, `SphericalHudson`, `Quantitative`,
`KernelsProp22`, and `Spin1Theorem`. Re-exports `exS2`, `eyS2` via `Hudson.PiRotation`.
-/

open scoped Matrix BigOperators

namespace Hudson

lemma rodriguesVec_zero (a : Sphere2) (v : Vec3) : rodriguesVec a 0 v = v := by
  ext i
  simp [rodriguesVec, Real.cos_zero, Real.sin_zero]

lemma rodriguesVec_add (a : Sphere2) (θ₁ θ₂ : ℝ) (v : Vec3) :
    rodriguesVec a θ₁ (rodriguesVec a θ₂ v) = rodriguesVec a (θ₁ + θ₂) v := by
  have ha : a.1 0 ^ 2 + a.1 1 ^ 2 + a.1 2 ^ 2 = 1 := by
    have := norm_sq_vec3 a.1; rw [a.2, one_pow] at this; exact this.symm
  have hcos : Real.cos (θ₁ + θ₂) = Real.cos θ₁ * Real.cos θ₂ - Real.sin θ₁ * Real.sin θ₂ :=
    Real.cos_add θ₁ θ₂
  have hsin : Real.sin (θ₁ + θ₂) = Real.sin θ₁ * Real.cos θ₂ + Real.cos θ₁ * Real.sin θ₂ :=
    Real.sin_add θ₁ θ₂
  ext i
  fin_cases i
  · simp only [rodriguesVec, cross3, dot3, mkVec3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hcos, hsin]
    linear_combination ((1 - Real.cos θ₁) * (1 - Real.cos θ₂) *
      (a.1 0 * v 0 + a.1 1 * v 1 + a.1 2 * v 2) * a.1 0 - Real.sin θ₁ * Real.sin θ₂ * v 0) * ha
  · simp only [rodriguesVec, cross3, dot3, mkVec3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hcos, hsin]
    linear_combination ((1 - Real.cos θ₁) * (1 - Real.cos θ₂) *
      (a.1 0 * v 0 + a.1 1 * v 1 + a.1 2 * v 2) * a.1 1 - Real.sin θ₁ * Real.sin θ₂ * v 1) * ha
  · simp only [rodriguesVec, cross3, dot3, mkVec3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hcos, hsin]
    linear_combination ((1 - Real.cos θ₁) * (1 - Real.cos θ₂) *
      (a.1 0 * v 0 + a.1 1 * v 1 + a.1 2 * v 2) * a.1 2 - Real.sin θ₁ * Real.sin θ₂ * v 2) * ha

lemma rodriguesVec_dot3 (a : Sphere2) (θ : ℝ) (u v : Vec3) :
    dot3 (rodriguesVec a θ u) (rodriguesVec a θ v) = dot3 u v := by
  have ha : a.1 0 ^ 2 + a.1 1 ^ 2 + a.1 2 ^ 2 = 1 := by
    have := norm_sq_vec3 a.1; rw [a.2, one_pow] at this; exact this.symm
  have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  simp only [rodriguesVec, dot3, cross3, mkVec3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination
    (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) * (hsc + Real.sin θ ^ 2 * ha) +
    (a.1 0 * u 0 + a.1 1 * u 1 + a.1 2 * u 2) * (a.1 0 * v 0 + a.1 1 * v 1 + a.1 2 * v 2) *
      ((1 - Real.cos θ) ^ 2 * ha - hsc)

lemma rodriguesVec_cross3 (a : Sphere2) (θ : ℝ) (u v : Vec3) :
    cross3 (rodriguesVec a θ u) (rodriguesVec a θ v) = rodriguesVec a θ (cross3 u v) := by
  have ha : a.1 0 ^ 2 + a.1 1 ^ 2 + a.1 2 ^ 2 = 1 := by
    have := norm_sq_vec3 a.1; rw [a.2, one_pow] at this; exact this.symm
  have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have h0 : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith
  have ha0 : a.1 0 ^ 2 = 1 - a.1 1 ^ 2 - a.1 2 ^ 2 := by linarith
  ext i
  fin_cases i <;>
  · simp [rodriguesVec, cross3, dot3, mkVec3]
    ring_nf
    simp only [h0]
    ring_nf
    simp only [show a.1 0 ^ 4 = (a.1 0 ^ 2) ^ 2 by ring,
      show a.1 0 ^ 3 = a.1 0 ^ 2 * a.1 0 by ring, ha0]
    ring

lemma spinRot_neg_eq_conjTranspose (twoJ : ℕ) (a : Vec3) (θ : ℝ) :
    spinRot twoJ a (-θ) = (spinRot twoJ a θ)ᴴ :=
  (spinRot_conjTranspose twoJ a θ).symm

lemma hasDerivAt_spinRot_entry (twoJ : ℕ) (a : Vec3) (t : ℝ) (r c : Fin (twoJ + 1)) :
    HasDerivAt (fun s : ℝ ↦ spinRot twoJ a s r c)
      ((spinRot twoJ a t * ((-Complex.I) • spinDotJ twoJ a)) r c) t := by
  have hd := hasDerivAt_spinRot twoJ a t
  rw [spinDotJ_commute_spinRot] at hd
  exact (hasDerivAt_pi.mp ((hasDerivAt_pi.mp hd) r)) c

lemma hasDerivAt_spinRot_neg_entry (twoJ : ℕ) (a : Vec3) (t : ℝ) (r c : Fin (twoJ + 1)) :
    HasDerivAt (fun s : ℝ ↦ spinRot twoJ a (-s) r c)
      ((spinRot twoJ a (-t) * (Complex.I • spinDotJ twoJ a)) r c) t := by
  have hd := hasDerivAt_spinRot_neg twoJ a t
  exact (hasDerivAt_pi.mp ((hasDerivAt_pi.mp hd) r)) c

end Hudson
