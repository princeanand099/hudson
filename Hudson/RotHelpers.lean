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

Provides Rodrigues geometry identities (`rodriguesVec_zero`, `rodriguesVec_add`) and
`spinRot` adjoint/entry derivative lemmas used across `Spin1NormalForm`, `PiRotationOrthog`,
`SphericalHudson`, `Quantitative`, `KernelsProp22`, and `Spin1Theorem`. Re-exports `exS2`,
`eyS2`, `rodriguesVec_dot3`, and `rodriguesVec_cross3` via `Hudson.PiRotation`.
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
