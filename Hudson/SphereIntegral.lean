/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import ChallengeDefs
import Hudson.Basic
import Hudson.PiRotation

/-!
# SO(3)-Invariance of `sphereNormIntegral` and `sphereMuIntegral`

This helper establishes `SO(3)`-invariance of `sphereNormIntegral`, `sphereMuIntegral`, and
`sphereMuIntegralC` under `rodriguesS2 a θ` by expressing `(4π / 3) * sphereNormIntegral F`
as the 3D Lebesgue integral of `fun x ↦ F (x / ‖x‖)` over the open unit ball `Metric.ball 0 1`
and applying `rodriguesLinearIsometryEquiv.measurePreserving`.
-/

open scoped BigOperators
open MeasureTheory

namespace Hudson

/-- Rodrigues rotation `rodriguesVec a θ` as a linear isometry equivalence of `Vec3`. -/
noncomputable def rodriguesLinearIsometryEquiv (a : Sphere2) (θ : ℝ) : Vec3 ≃ₗᵢ[ℝ] Vec3 where
  toFun := rodriguesVec a θ
  invFun := rodriguesVec a (-θ)
  map_add' u v := by
    ext i; fin_cases i <;>
      simp only [rodriguesVec, cross3, dot3, mkVec3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] <;> ring
  map_smul' c u := by
    ext i; fin_cases i <;>
      simp only [rodriguesVec, cross3, dot3, mkVec3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        RingHom.id_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] <;> ring
  left_inv u := by
    have ha : a.1 0 ^ 2 + a.1 1 ^ 2 + a.1 2 ^ 2 = 1 := by
      have := norm_sq_vec3 a.1; rw [a.2, one_pow] at this; exact this.symm
    have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    ext i; fin_cases i
    · simp only [rodriguesVec, cross3, dot3, mkVec3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Real.cos_neg, Real.sin_neg, Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      linear_combination
        (u 0 * Real.sin θ ^ 2 +
          (a.1 0 * u 0 + a.1 1 * u 1 + a.1 2 * u 2) * a.1 0 * (1 - Real.cos θ) ^ 2) * ha +
        (u 0 - (a.1 0 * u 0 + a.1 1 * u 1 + a.1 2 * u 2) * a.1 0) * hsc
    · simp only [rodriguesVec, cross3, dot3, mkVec3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Real.cos_neg, Real.sin_neg, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      linear_combination
        (u 1 * Real.sin θ ^ 2 +
          (a.1 0 * u 0 + a.1 1 * u 1 + a.1 2 * u 2) * a.1 1 * (1 - Real.cos θ) ^ 2) * ha +
        (u 1 - (a.1 0 * u 0 + a.1 1 * u 1 + a.1 2 * u 2) * a.1 1) * hsc
    · simp only [rodriguesVec, cross3, dot3, mkVec3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Real.cos_neg, Real.sin_neg, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      linear_combination
        (u 2 * Real.sin θ ^ 2 +
          (a.1 0 * u 0 + a.1 1 * u 1 + a.1 2 * u 2) * a.1 2 * (1 - Real.cos θ) ^ 2) * ha +
        (u 2 - (a.1 0 * u 0 + a.1 1 * u 1 + a.1 2 * u 2) * a.1 2) * hsc
  right_inv u := by
    have ha : a.1 0 ^ 2 + a.1 1 ^ 2 + a.1 2 ^ 2 = 1 := by
      have := norm_sq_vec3 a.1; rw [a.2, one_pow] at this; exact this.symm
    have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    ext i; fin_cases i
    · simp only [rodriguesVec, cross3, dot3, mkVec3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Real.cos_neg, Real.sin_neg, Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      linear_combination
        (u 0 * Real.sin θ ^ 2 +
          (a.1 0 * u 0 + a.1 1 * u 1 + a.1 2 * u 2) * a.1 0 * (1 - Real.cos θ) ^ 2) * ha +
        (u 0 - (a.1 0 * u 0 + a.1 1 * u 1 + a.1 2 * u 2) * a.1 0) * hsc
    · simp only [rodriguesVec, cross3, dot3, mkVec3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Real.cos_neg, Real.sin_neg, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      linear_combination
        (u 1 * Real.sin θ ^ 2 +
          (a.1 0 * u 0 + a.1 1 * u 1 + a.1 2 * u 2) * a.1 1 * (1 - Real.cos θ) ^ 2) * ha +
        (u 1 - (a.1 0 * u 0 + a.1 1 * u 1 + a.1 2 * u 2) * a.1 1) * hsc
    · simp only [rodriguesVec, cross3, dot3, mkVec3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Real.cos_neg, Real.sin_neg, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      linear_combination
        (u 2 * Real.sin θ ^ 2 +
          (a.1 0 * u 0 + a.1 1 * u 1 + a.1 2 * u 2) * a.1 2 * (1 - Real.cos θ) ^ 2) * ha +
        (u 2 - (a.1 0 * u 0 + a.1 1 * u 1 + a.1 2 * u 2) * a.1 2) * hsc
  norm_map' u := by
    have h1 := rodriguesVec_dot3 a θ u u
    have h2 : ‖rodriguesVec a θ u‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [norm_sq_vec3, norm_sq_vec3]; unfold dot3 at h1; linarith
    nlinarith [norm_nonneg (rodriguesVec a θ u), norm_nonneg u]

/-- Spherical-coordinate map `(r, u, φ) ↦ (r √(1-u²) cos φ, r √(1-u²) sin φ, r u)` on `Vec3`. -/
noncomputable def sphereBallMap (p : Vec3) : Vec3 :=
  mkVec3 (p 0 * Real.sqrt (1 - p 1 ^ 2) * Real.cos (p 2))
         (p 0 * Real.sqrt (1 - p 1 ^ 2) * Real.sin (p 2))
         (p 0 * p 1)

/-- Open parameter box `(0, 1) × (-1, 1) × (0, 2π)` in `Vec3`. -/
def sphereBallBox : Set Vec3 :=
  {p : Vec3 | p 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ p 1 ∈ Set.Ioo (-1 : ℝ) 1 ∧
    p 2 ∈ Set.Ioo (0 : ℝ) (2 * Real.pi)}

lemma measurableSet_sphereBallBox : MeasurableSet sphereBallBox := by
  have h0 : Continuous (fun p : Vec3 ↦ p 0) := (EuclideanSpace.proj 0).continuous
  have h1 : Continuous (fun p : Vec3 ↦ p 1) := (EuclideanSpace.proj 1).continuous
  have h2 : Continuous (fun p : Vec3 ↦ p 2) := (EuclideanSpace.proj 2).continuous
  exact (isOpen_Ioo.preimage h0).measurableSet.inter
    ((isOpen_Ioo.preimage h1).measurableSet.inter (isOpen_Ioo.preimage h2).measurableSet)

lemma norm_sphereBallMap {p : Vec3} (hr : 0 ≤ p 0) (hu : p 1 ∈ Set.Icc (-1 : ℝ) 1) :
    ‖sphereBallMap p‖ = p 0 := by
  have h1u : 0 ≤ 1 - p 1 ^ 2 := by nlinarith [hu.1, hu.2]
  have hsq : ‖sphereBallMap p‖ ^ 2 = p 0 ^ 2 := by
    rw [norm_sq_vec3]
    simp only [sphereBallMap, mkVec3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hsc := Real.cos_sq_add_sin_sq (p 2)
    have hrt := Real.sq_sqrt h1u
    linear_combination (p 0 ^ 2 * Real.sqrt (1 - p 1 ^ 2) ^ 2) * hsc + (p 0 ^ 2) * hrt
  nlinarith [norm_nonneg (sphereBallMap p), hr]

lemma injOn_sphereBallMap : Set.InjOn sphereBallMap sphereBallBox := by
  intro p hp q hq heq
  have hp_norm : ‖sphereBallMap p‖ = p 0 :=
    norm_sphereBallMap hp.1.1.le ⟨hp.2.1.1.le, hp.2.1.2.le⟩
  have hq_norm : ‖sphereBallMap q‖ = q 0 :=
    norm_sphereBallMap hq.1.1.le ⟨hq.2.1.1.le, hq.2.1.2.le⟩
  have h0 : p 0 = q 0 := by rw [← hp_norm, heq, hq_norm]
  have h2_eq : p 0 * p 1 = q 0 * q 1 := by
    have := congr_arg (fun v : Vec3 ↦ v 2) heq
    simpa [sphereBallMap, mkVec3] using this
  have h1 : p 1 = q 1 := mul_left_cancel₀ hp.1.1.ne' (by rw [h2_eq, h0])
  have hrad_pos : 0 < p 0 * Real.sqrt (1 - p 1 ^ 2) :=
    mul_pos hp.1.1 (Real.sqrt_pos.mpr (by nlinarith [hp.2.1.1, hp.2.1.2]))
  have hcos : Real.cos (p 2) = Real.cos (q 2) := by
    have := congr_arg (fun v : Vec3 ↦ v 0) heq
    simp only [sphereBallMap, mkVec3, Matrix.cons_val_zero] at this
    rw [h0, h1] at this
    exact mul_left_cancel₀ (by rw [← h0, ← h1]; exact hrad_pos.ne') this
  have hsin : Real.sin (p 2) = Real.sin (q 2) := by
    have := congr_arg (fun v : Vec3 ↦ v 1) heq
    simp only [sphereBallMap, mkVec3, Matrix.cons_val_one] at this
    rw [h0, h1] at this
    exact mul_left_cancel₀ (by rw [← h0, ← h1]; exact hrad_pos.ne') this
  have hexp : Complex.exp (((p 2 - q 2 : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.exp_mul_I, Complex.exp_mul_I,
      hcos, hsin, div_self]
    rw [← Complex.exp_mul_I]; exact Complex.exp_ne_zero _
  rw [Complex.exp_eq_one_iff] at hexp
  obtain ⟨k, hk⟩ := hexp
  have hk_real : p 2 - q 2 = (k : ℝ) * (2 * Real.pi) := by
    have him := congr_arg Complex.im hk
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_mul, sub_zero,
      Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat] at him
    linarith
  have hk0 : k = 0 := by
    have hlt1 : (-1 : ℝ) < (k : ℝ) := by nlinarith [hp.2.2.1, hq.2.2.2, Real.pi_pos]
    have hlt2 : (k : ℝ) < 1 := by nlinarith [hp.2.2.2, hq.2.2.1, Real.pi_pos]
    have h1' : (-1 : ℤ) < k := by exact_mod_cast hlt1
    have h2' : k < (1 : ℤ) := by exact_mod_cast hlt2
    omega
  have h2 : p 2 = q 2 := by rw [hk0, Int.cast_zero, zero_mul] at hk_real; linarith
  ext i; fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- Jacobian matrix of `sphereBallMap` at `p = (r, u, φ)` with `s = √(1 - u²)`. -/
noncomputable def sphereBallJacMat (p : Vec3) : Matrix (Fin 3) (Fin 3) ℝ :=
  let r := p 0
  let u := p 1
  let φ := p 2
  let s := Real.sqrt (1 - u ^ 2)
  ![![s * Real.cos φ, -r * (u / s) * Real.cos φ, -r * s * Real.sin φ],
    ![s * Real.sin φ, -r * (u / s) * Real.sin φ,  r * s * Real.cos φ],
    ![u,               r,                          0]]

lemma det_sphereBallJacMat {p : Vec3} (hu : p 1 ∈ Set.Ioo (-1 : ℝ) 1) :
    (sphereBallJacMat p).det = -(p 0) ^ 2 := by
  have h1u : 0 < 1 - p 1 ^ 2 := by nlinarith [hu.1, hu.2]
  have hs_pos : 0 < Real.sqrt (1 - p 1 ^ 2) := Real.sqrt_pos.mpr h1u
  have hs_ne : Real.sqrt (1 - p 1 ^ 2) ≠ 0 := hs_pos.ne'
  have hs_sq : Real.sqrt (1 - p 1 ^ 2) ^ 2 = 1 - p 1 ^ 2 := Real.sq_sqrt h1u.le
  have hsc : Real.cos (p 2) ^ 2 + Real.sin (p 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (p 2)
  simp only [sphereBallJacMat, Matrix.det_fin_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  field_simp [hs_ne]
  linear_combination (-(p 0 ^ 2 * Real.sqrt (1 - p 1 ^ 2) ^ 2) - p 0 ^ 2 * p 1 ^ 2) * hsc -
    p 0 ^ 2 * hs_sq

/-- Jacobian as a continuous linear map `Vec3 →L[ℝ] Vec3`. -/
noncomputable def sphereBallFDeriv (p : Vec3) : Vec3 →L[ℝ] Vec3 :=
  (Matrix.toLin (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (sphereBallJacMat p)).toContinuousLinearMap

lemma det_sphereBallFDeriv {p : Vec3} (hu : p 1 ∈ Set.Ioo (-1 : ℝ) 1) :
    (sphereBallFDeriv p).toLinearMap.det = -(p 0) ^ 2 := by
  unfold sphereBallFDeriv
  rw [LinearMap.coe_toContinuousLinearMap', LinearMap.det_toLin]
  exact det_sphereBallJacMat hu

lemma hasFDerivAt_sphereBallMap {p : Vec3} (hp : p ∈ sphereBallBox) :
    HasFDerivAt sphereBallMap (sphereBallFDeriv p) p := by
  have h1u : 0 < 1 - p 1 ^ 2 := by nlinarith [hp.2.1.1, hp.2.1.2]
  have hs_pos : 0 < Real.sqrt (1 - p 1 ^ 2) := Real.sqrt_pos.mpr h1u
  have h0 : HasFDerivAt (fun q : Vec3 ↦ q 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt
  have h1 : HasFDerivAt (fun q : Vec3 ↦ q 1) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt
  have h2 : HasFDerivAt (fun q : Vec3 ↦ q 2) (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt
  have hsqrt : HasFDerivAt (fun q : Vec3 ↦ Real.sqrt (1 - q 1 ^ 2))
      ((-p 1 / Real.sqrt (1 - p 1 ^ 2)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) p := by
    have hd : HasDerivAt (fun u : ℝ ↦ Real.sqrt (1 - u ^ 2))
        (-p 1 / Real.sqrt (1 - p 1 ^ 2)) (p 1) := by
      have hsub : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2) (-2 * p 1) (p 1) := by
        have h := (hasDerivAt_const (p 1) (1 : ℝ)).sub ((hasDerivAt_id' (p 1)).pow 2)
        convert h using 1; ring
      have hrt := hsub.sqrt h1u.ne'
      convert hrt using 1; field_simp [hs_pos.ne']; ring
    exact hd.comp_hasFDerivAt p h1
  have hcos : HasFDerivAt (fun q : Vec3 ↦ Real.cos (q 2))
      ((-Real.sin (p 2)) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) p :=
    (Real.hasDerivAt_cos (p 2)).comp_hasFDerivAt p h2
  have hsin : HasFDerivAt (fun q : Vec3 ↦ Real.sin (q 2))
      ((Real.cos (p 2)) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) p :=
    (Real.hasDerivAt_sin (p 2)).comp_hasFDerivAt p h2
  have hc0 := (h0.mul hsqrt).mul hcos
  have hc1 := (h0.mul hsqrt).mul hsin
  have hc2 := h0.mul h1
  have hpi : HasFDerivAt (fun q : Vec3 ↦ (WithLp.equiv 2 (Fin 3 → ℝ)) (sphereBallMap q))
      ((EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearEquiv.toContinuousLinearMap.comp
        (sphereBallFDeriv p)) p := by
    rw [hasFDerivAt_pi]
    intro i; fin_cases i
    · convert hc0 using 1
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, smul_eq_mul, sphereBallFDeriv, sphereBallJacMat,
        EuclideanSpace.proj_apply, LinearMap.coe_toContinuousLinearMap',
        ContinuousLinearEquiv.coe_coe, EuclideanSpace.equiv_apply, Matrix.toLin_apply,
        EuclideanSpace.basisFun_repr, Fin.sum_univ_three, Matrix.mulVec, dotProduct,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, PiLp.toLp_apply]
      field_simp [hs_pos.ne']
      ring
    · convert hc1 using 1
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, smul_eq_mul, sphereBallFDeriv, sphereBallJacMat,
        EuclideanSpace.proj_apply, LinearMap.coe_toContinuousLinearMap',
        ContinuousLinearEquiv.coe_coe, EuclideanSpace.equiv_apply, Matrix.toLin_apply,
        EuclideanSpace.basisFun_repr, Fin.sum_univ_three, Matrix.mulVec, dotProduct,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, PiLp.toLp_apply]
      field_simp [hs_pos.ne']
      ring
    · convert hc2 using 1
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, smul_eq_mul, sphereBallFDeriv, sphereBallJacMat,
        EuclideanSpace.proj_apply, LinearMap.coe_toContinuousLinearMap',
        ContinuousLinearEquiv.coe_coe, EuclideanSpace.equiv_apply, Matrix.toLin_apply,
        EuclideanSpace.basisFun_repr, Fin.sum_univ_three, Matrix.mulVec, dotProduct,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, PiLp.toLp_apply]
      ring
  have hback := (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearEquiv.hasFDerivAt.comp p hpi
  convert hback using 1
  · funext q; simp
  · ext v i; simp

lemma sphereBallMap_image_ae_eq_ball :
    sphereBallMap '' sphereBallBox =ᵐ[volume] Metric.ball (0 : Vec3) 1 := by
  have hsub : sphereBallMap '' sphereBallBox ⊆ Metric.ball (0 : Vec3) 1 := by
    rintro _ ⟨p, hp, rfl⟩
    rw [Metric.mem_ball, dist_zero_right, norm_sphereBallMap hp.1.1.le ⟨hp.2.1.1.le, hp.2.1.2.le⟩]
    exact hp.1.2
  have hnull : volume ({y : Vec3 | y 1 = 0} : Set Vec3) = 0 := by
    let K : Submodule ℝ Vec3 := LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).toLinearMap
    have hK_ne : K ≠ ⊤ := by
      intro htop
      have hmem : eyS2.1 ∈ K := by rw [htop]; trivial
      have h0 : eyS2.1 1 = 0 := hmem
      simp [eyS2, mkVec3] at h0
    have hset : ({y : Vec3 | y 1 = 0} : Set Vec3) = (K : Set Vec3) := rfl
    rw [hset]
    exact Measure.addHaar_submodule volume K hK_ne
  have hdiff : Metric.ball (0 : Vec3) 1 \ sphereBallMap '' sphereBallBox ⊆ {y : Vec3 | y 1 = 0} := by
    intro y ⟨hyB, hyNot⟩
    by_contra hy1
    apply hyNot
    rw [Metric.mem_ball, dist_zero_right] at hyB
    have hr_pos : 0 < ‖y‖ := by
      have hsq := norm_sq_vec3 y
      have : 0 < y 1 ^ 2 := sq_pos_of_ne_zero hy1
      nlinarith [sq_nonneg (y 0), sq_nonneg (y 2), norm_nonneg y]
    set r : ℝ := ‖y‖
    set u : ℝ := y 2 / r
    have hu_lt : u ^ 2 < 1 := by
      have hsq := norm_sq_vec3 y
      have hxy : 0 < y 0 ^ 2 + y 1 ^ 2 := by nlinarith [sq_pos_of_ne_zero hy1, sq_nonneg (y 0)]
      have h1 : y 2 ^ 2 < r ^ 2 := by nlinarith
      rw [show u ^ 2 = y 2 ^ 2 / r ^ 2 by dsimp [u]; ring]
      exact (div_lt_one (sq_pos_of_pos hr_pos)).mpr h1
    have hu_mem : u ∈ Set.Ioo (-1 : ℝ) 1 := by
      constructor <;> nlinarith
    have h1u_pos : 0 < 1 - u ^ 2 := by linarith
    set s : ℝ := Real.sqrt (1 - u ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr h1u_pos
    have hrs_pos : 0 < r * s := mul_pos hr_pos hs_pos
    let z : ℂ := ⟨y 0 / (r * s), y 1 / (r * s)⟩
    have hz_norm : ‖z‖ = 1 := by
      have hsq : ‖z‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        dsimp [z]
        have hnsq := norm_sq_vec3 y
        have hs_sq : s ^ 2 = 1 - u ^ 2 := Real.sq_sqrt h1u_pos.le
        have h1 : (r * s) ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
          have : r ^ 2 * (1 - u ^ 2) = r ^ 2 - y 2 ^ 2 := by
            dsimp [u]; field_simp [hr_pos.ne']
          nlinarith [hs_sq]
        field_simp [hrs_pos.ne']
        nlinarith [h1]
      nlinarith [norm_nonneg z]
    have hz_ne : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hz_norm; norm_num at hz_norm
    let φ : ℝ := if 0 < y 1 then Complex.arg z else Complex.arg z + 2 * Real.pi
    have hφ_mem : φ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) := by
      dsimp [φ]
      split_ifs with hy1p
      · have hzim : 0 < z.im := div_pos hy1p hrs_pos
        exact ⟨Complex.arg_pos_iff.mpr (Or.inl hzim),
          lt_of_le_of_lt (Complex.arg_le_pi z) (by linarith [Real.pi_pos])⟩
      · have hy1n : y 1 < 0 := lt_of_le_of_ne (le_of_not_gt hy1p) hy1
        have hzim : z.im < 0 := div_neg_of_neg_of_pos hy1n hrs_pos
        have harg_neg : Complex.arg z < 0 := Complex.arg_neg_iff.mpr hzim
        have harg_gt : -Real.pi < Complex.arg z := Complex.neg_pi_lt_arg z
        exact ⟨by linarith [Real.pi_pos], by linarith⟩
    have hcos : Real.cos φ = y 0 / (r * s) := by
      dsimp [φ]
      split_ifs
      · simpa [hz_norm, z] using Complex.cos_arg hz_ne
      · rw [Real.cos_add_two_pi]; simpa [hz_norm, z] using Complex.cos_arg hz_ne
    have hsin : Real.sin φ = y 1 / (r * s) := by
      dsimp [φ]
      split_ifs
      · simpa [hz_norm, z] using Complex.sin_arg z
      · rw [Real.sin_add_two_pi]; simpa [hz_norm, z] using Complex.sin_arg z
    refine ⟨mkVec3 r u φ, ⟨⟨hr_pos, hyB⟩, hu_mem, hφ_mem⟩, ?_⟩
    ext i; fin_cases i
    · simp only [sphereBallMap, mkVec3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      change r * s * Real.cos φ = y 0
      rw [hcos, mul_div_cancel₀ _ hrs_pos.ne']
    · simp only [sphereBallMap, mkVec3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      change r * s * Real.sin φ = y 1
      rw [hsin, mul_div_cancel₀ _ hrs_pos.ne']
    · simp only [sphereBallMap, mkVec3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      change r * u = y 2
      dsimp [u]; exact mul_div_cancel₀ _ hr_pos.ne'
  rw [Filter.EventuallyEq, ae_iff]
  refine measure_mono_null ?_ hnull
  intro y hy
  simp only [Set.mem_setOf_eq, eq_iff_iff, not_iff] at hy
  by_cases hyB : y ∈ Metric.ball (0 : Vec3) 1
  · exact hdiff ⟨hyB, fun hmem ↦ hy (iff_of_true hmem hyB)⟩
  · exact absurd (fun hmem ↦ hyB (hsub hmem)) (by tauto)

/-- Measure-preserving equivalence `Vec3 ≃ᵐ ℝ × (ℝ × ℝ)` sending `v ↦ (v 0, (v 1, v 2))`. -/
noncomputable def vec3MeasEquivProd : Vec3 ≃ᵐ ℝ × (ℝ × ℝ) :=
  (EuclideanSpace.measurableEquiv (Fin 3)).trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.finTwoArrow)))

lemma measurePreserving_vec3MeasEquivProd :
    MeasurePreserving vec3MeasEquivProd volume volume := by
  refine (EuclideanSpace.volume_preserving_measurableEquiv (Fin 3)).trans ?_
  refine (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).trans ?_
  exact (MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ)

lemma vec3MeasEquivProd_apply (v : Vec3) :
    vec3MeasEquivProd v = (v 0, (v 1, v 2)) := rfl

/-- The 3D unit-ball integral of the radial extension of `F : Sphere2 → ℝ` equals
`(4π / 3) * sphereNormIntegral F`. -/
lemma ball_integral_eq_sphereNormIntegral {F : Sphere2 → ℝ} (hF : Continuous F) :
    ∫ x in Metric.ball (0 : Vec3) 1,
      (if h : x = 0 then (0 : ℝ) else F ⟨‖x‖⁻¹ • x, by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩) =
      (4 * Real.pi / 3) * sphereNormIntegral F := by
  let g : Vec3 → ℝ := fun x ↦
    if h : x = 0 then 0 else F ⟨‖x‖⁻¹ • x, by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩
  change ∫ x in Metric.ball (0 : Vec3) 1, g x = (4 * Real.pi / 3) * sphereNormIntegral F
  rw [← setIntegral_congr_set sphereBallMap_image_ae_eq_ball]
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_sphereBallBox
    (fun p hp ↦ (hasFDerivAt_sphereBallMap hp).hasFDerivWithinAt) injOn_sphereBallMap g]
  have hcongr : ∫ p in sphereBallBox, |(sphereBallFDeriv p).toLinearMap.det| • g (sphereBallMap p) =
      ∫ p in sphereBallBox, (p 0) ^ 2 * F (spherePtS2 (p 1) (p 2)) := by
    refine setIntegral_congr_fun measurableSet_sphereBallBox fun p hp ↦ ?_
    rw [det_sphereBallFDeriv hp.2.1, abs_neg, abs_of_nonneg (sq_nonneg (p 0)), smul_eq_mul]
    have hnorm : ‖sphereBallMap p‖ = p 0 :=
      norm_sphereBallMap hp.1.1.le ⟨hp.2.1.1.le, hp.2.1.2.le⟩
    have hne : sphereBallMap p ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hnorm; linarith [hp.1.1]
    have hpt : (⟨‖sphereBallMap p‖⁻¹ • sphereBallMap p, by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]⟩ : Sphere2) =
        spherePtS2 (p 1) (p 2) := by
      ext i
      rw [hnorm]
      have hclamp : max (-1 : ℝ) (min 1 (p 1)) = p 1 := by
        rw [min_eq_right hp.2.1.2.le, max_eq_right hp.2.1.1.le]
      fin_cases i <;>
        simp only [sphereBallMap, spherePtS2, spherePtVec, mkVec3, PiLp.smul_apply, smul_eq_mul,
          hclamp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      · field_simp [hp.1.1.ne']
      · field_simp [hp.1.1.ne']
      · field_simp [hp.1.1.ne']
    dsimp [g]
    rw [dif_neg hne, hpt]
  rw [hcongr]
  let sProd : Set (ℝ × (ℝ × ℝ)) :=
    Set.Ioo (0 : ℝ) 1 ×ˢ (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi))
  have hpre : vec3MeasEquivProd ⁻¹' sProd = sphereBallBox := by
    ext p; simp [sProd, sphereBallBox, vec3MeasEquivProd_apply]
  have hpush := measurePreserving_vec3MeasEquivProd.setIntegral_preimage_emb
    vec3MeasEquivProd.measurableEmbedding
    (fun q : ℝ × (ℝ × ℝ) ↦ q.1 ^ 2 * F (spherePtS2 q.2.1 q.2.2)) sProd
  rw [hpre] at hpush
  have hpush' : ∫ p in sphereBallBox, p 0 ^ 2 * F (spherePtS2 (p 1) (p 2)) =
      ∫ q in sProd, q.1 ^ 2 * F (spherePtS2 q.2.1 q.2.2) := hpush
  rw [hpush']
  have hF_pt_cont : Continuous (fun q : ℝ × ℝ ↦ F (spherePtS2 q.1 q.2)) := by
    refine hF.comp (Continuous.subtype_mk ?_ _)
    unfold spherePtVec mkVec3
    refine (WithLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact (Real.continuous_sqrt.comp (continuous_const.sub
        ((continuous_const.max (continuous_const.min continuous_fst)).pow 2))).mul
        (Real.continuous_cos.comp continuous_snd)
    · exact (Real.continuous_sqrt.comp (continuous_const.sub
        ((continuous_const.max (continuous_const.min continuous_fst)).pow 2))).mul
        (Real.continuous_sin.comp continuous_snd)
    · exact continuous_const.max (continuous_const.min continuous_fst)
  have hint_prod : IntegrableOn (fun q : ℝ × (ℝ × ℝ) ↦ q.1 ^ 2 * F (spherePtS2 q.2.1 q.2.2))
      sProd volume := by
    have hcont : Continuous (fun q : ℝ × (ℝ × ℝ) ↦ q.1 ^ 2 * F (spherePtS2 q.2.1 q.2.2)) :=
      (continuous_fst.pow 2).mul (hF_pt_cont.comp continuous_snd)
    have hsub : sProd ⊆ Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
      Set.prod_mono Set.Ioo_subset_Icc_self
        (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
    exact (hcont.integrableOn_compact
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).mono_set hsub
  rw [MeasureTheory.setIntegral_prod _ hint_prod]
  have hinner_int : IntegrableOn (fun q : ℝ × ℝ ↦ F (spherePtS2 q.1 q.2))
      (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi)) volume :=
    (hF_pt_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
  simp_rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_mul_const]
  rw [MeasureTheory.setIntegral_prod _ hinner_int]
  rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  simp_rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hr2 : ∫ r in (0 : ℝ)..1, r ^ 2 = 1 / 3 := by
    rw [integral_pow]; norm_num
  rw [hr2]
  unfold sphereNormIntegral
  ring

/-- `SO(3)`-invariance of `sphereNormIntegral` under `rodriguesS2 a θ`. -/
theorem sphereNormIntegral_rodriguesS2 (a : Sphere2) (θ : ℝ)
    {F : Sphere2 → ℝ} (hF : Continuous F) :
    sphereNormIntegral (fun n ↦ F (rodriguesS2 a θ n)) = sphereNormIntegral F := by
  have hF_rot : Continuous (fun n : Sphere2 ↦ F (rodriguesS2 a θ n)) := by
    refine hF.comp (Continuous.subtype_mk ?_ _)
    exact (rodriguesLinearIsometryEquiv a θ).continuous.comp continuous_subtype_val
  have h1 := ball_integral_eq_sphereNormIntegral hF_rot
  have h2 := ball_integral_eq_sphereNormIntegral hF
  let R := rodriguesLinearIsometryEquiv a θ
  let g : Vec3 → ℝ := fun x ↦
    if h : x = 0 then 0 else F ⟨‖x‖⁻¹ • x, by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩
  have hpreB : R ⁻¹' Metric.ball (0 : Vec3) 1 = Metric.ball (0 : Vec3) 1 := by
    ext x; simp [Metric.mem_ball, dist_zero_right, R.norm_map]
  have hpres := R.measurePreserving.setIntegral_preimage_emb R.toHomeomorph.measurableEmbedding
    g (Metric.ball (0 : Vec3) 1)
  rw [hpreB] at hpres
  have heq : ∫ x in Metric.ball (0 : Vec3) 1,
      (if h : x = 0 then (0 : ℝ) else F (rodriguesS2 a θ ⟨‖x‖⁻¹ • x, by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩)) =
      ∫ x in Metric.ball (0 : Vec3) 1, g (R x) := by
    refine setIntegral_congr_fun measurableSet_ball fun x _ ↦ ?_
    by_cases hx : x = 0
    · subst hx; simp [g, R]
    · have hRx : R x ≠ 0 := by intro h0; exact hx (R.injective (by simpa using h0))
      dsimp [g]
      rw [dif_neg hx, dif_neg hRx]
      congr 1; ext i
      have hsmul : ‖R x‖⁻¹ • R x = R (‖x‖⁻¹ • x) := by rw [R.norm_map, R.map_smul]
      exact congr_fun (congr_arg WithLp.ofLp hsmul.symm) i
  have hmul : (4 * Real.pi / 3) * sphereNormIntegral (fun n ↦ F (rodriguesS2 a θ n)) =
      (4 * Real.pi / 3) * sphereNormIntegral F := by
    rw [← h1, heq, hpres, h2]
  exact mul_left_cancel₀ (by positivity : (4 * Real.pi / 3 : ℝ) ≠ 0) hmul

/-- `SO(3)`-invariance of `sphereMuIntegral`. -/
theorem sphereMuIntegral_rodriguesS2 (twoJ : ℕ) (a : Sphere2) (θ : ℝ)
    {F : Sphere2 → ℝ} (hF : Continuous F) :
    sphereMuIntegral twoJ (fun n ↦ F (rodriguesS2 a θ n)) = sphereMuIntegral twoJ F := by
  unfold sphereMuIntegral
  rw [sphereNormIntegral_rodriguesS2 a θ hF]

/-- `SO(3)`-invariance of `sphereMuIntegralC`. -/
theorem sphereMuIntegralC_rodriguesS2 (twoJ : ℕ) (a : Sphere2) (θ : ℝ)
    {F : Sphere2 → ℂ} (hF : Continuous F) :
    sphereMuIntegralC twoJ (fun n ↦ F (rodriguesS2 a θ n)) = sphereMuIntegralC twoJ F := by
  have hre := sphereNormIntegral_rodriguesS2 a θ (Complex.continuous_re.comp hF)
  have him := sphereNormIntegral_rodriguesS2 a θ (Complex.continuous_im.comp hF)
  have hsplit : ∀ G : Sphere2 → ℂ, Continuous G →
      sphereMuIntegralC twoJ G =
        ((twoJ : ℂ) + 1) * ((sphereNormIntegral (fun n ↦ (G n).re) : ℂ) +
          Complex.I * (sphereNormIntegral (fun n ↦ (G n).im) : ℂ)) := by
    intro G hG
    have hpt_cont : Continuous (fun q : ℝ × ℝ ↦ G (spherePtS2 q.1 q.2)) := by
      refine hG.comp (Continuous.subtype_mk ?_ _)
      unfold spherePtVec mkVec3
      refine (WithLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
      fin_cases i
      · exact (Real.continuous_sqrt.comp (continuous_const.sub
          ((continuous_const.max (continuous_const.min continuous_fst)).pow 2))).mul
          (Real.continuous_cos.comp continuous_snd)
      · exact (Real.continuous_sqrt.comp (continuous_const.sub
          ((continuous_const.max (continuous_const.min continuous_fst)).pow 2))).mul
          (Real.continuous_sin.comp continuous_snd)
      · exact continuous_const.max (continuous_const.min continuous_fst)
    have hinner : ∀ u : ℝ,
        ∫ φ in (0 : ℝ)..(2 * Real.pi), G (spherePtS2 u φ) =
          ((∫ φ in (0 : ℝ)..(2 * Real.pi), (G (spherePtS2 u φ)).re : ℝ) : ℂ) +
          Complex.I * ((∫ φ in (0 : ℝ)..(2 * Real.pi), (G (spherePtS2 u φ)).im : ℝ) : ℂ) := by
      intro u
      have hGu : Continuous (fun φ ↦ G (spherePtS2 u φ)) :=
        hpt_cont.comp (continuous_const.prodMk continuous_id)
      have hre_eq := Complex.reCLM.intervalIntegral_comp_comm (hGu.intervalIntegrable 0 (2 * Real.pi))
      have him_eq := Complex.imCLM.intervalIntegral_comp_comm (hGu.intervalIntegrable 0 (2 * Real.pi))
      apply Complex.ext
      · simp [Complex.reCLM_apply] at hre_eq ⊢; exact hre_eq.symm
      · simp [Complex.imCLM_apply] at him_eq ⊢; exact him_eq.symm
    have houter_re : Continuous (fun u : ℝ ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi), (G (spherePtS2 u φ)).re) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (Complex.continuous_re.comp hpt_cont) 0 (2 * Real.pi)
    have houter_im : Continuous (fun u : ℝ ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi), (G (spherePtS2 u φ)).im) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (Complex.continuous_im.comp hpt_cont) 0 (2 * Real.pi)
    unfold sphereMuIntegralC sphereNormIntegral
    simp_rw [hinner]
    rw [intervalIntegral.integral_add
      ((Complex.continuous_ofReal.comp houter_re).intervalIntegrable _ _)
      ((continuous_const.mul (Complex.continuous_ofReal.comp houter_im)).intervalIntegrable _ _)]
    rw [intervalIntegral.integral_const_mul]
    have h1 := Complex.ofRealCLM.intervalIntegral_comp_comm (houter_re.intervalIntegrable (-1) 1)
    have h2 := Complex.ofRealCLM.intervalIntegral_comp_comm (houter_im.intervalIntegrable (-1) 1)
    simp only [Complex.ofRealCLM_apply] at h1 h2
    rw [h1, h2]
    push_cast; ring
  have hF_rot : Continuous (fun n : Sphere2 ↦ F (rodriguesS2 a θ n)) :=
    hF.comp (Continuous.subtype_mk ((rodriguesLinearIsometryEquiv a θ).continuous.comp
      continuous_subtype_val) _)
  rw [hsplit _ hF_rot, hsplit _ hF, hre, him]

end Hudson
