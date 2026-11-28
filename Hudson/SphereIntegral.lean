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
`sphereMuIntegralC` under `rodriguesS2 a θ` by identifying `(4π / 3) * sphereNormIntegral F`
with the 3D Lebesgue integral over the Euclidean open unit ball in `Fin 3 → ℝ` and applying
the change-of-variables formula `integral_image_eq_integral_abs_det_fderiv_smul`.
-/

open scoped BigOperators Matrix
open MeasureTheory

namespace Hudson

/-! ### 1. Continuity of Parametric Interval Integrals, `spherePtS2`, and `rodriguesS2` -/

/-- Continuity of `u ↦ ∫ φ in a..b, F u φ` for any jointly continuous `F : ℝ → ℝ → ℝ`. -/
lemma continuous_intervalIntegral_of_continuous {a b : ℝ} (hab : a ≤ b)
    {F : ℝ → ℝ → ℝ} (hF : Continuous (Function.uncurry F)) :
    Continuous (fun u : ℝ ↦ ∫ φ in a..b, F u φ) := by
  rw [Metric.continuous_iff]
  intro u0 ε hε
  have huc : UniformContinuousOn (Function.uncurry F) (Set.Icc (u0 - 1) (u0 + 1) ×ˢ Set.Icc a b) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hF.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  have hba_pos : 0 < b - a + 1 := by linarith
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / (b - a + 1)) (div_pos hε hba_pos)
  refine ⟨min δ 1, lt_min hδ_pos zero_lt_one, fun u hu ↦ ?_⟩
  rw [Real.dist_eq] at hu ⊢
  have hu_mem : u ∈ Set.Icc (u0 - 1) (u0 + 1) := by
    have := abs_lt.mp (lt_of_lt_of_le hu (min_le_right _ _)); constructor <;> linarith
  have hu0_mem : u0 ∈ Set.Icc (u0 - 1) (u0 + 1) := ⟨by linarith, by linarith⟩
  have hsub : (∫ φ in a..b, F u φ) - (∫ φ in a..b, F u0 φ) = ∫ φ in a..b, (F u φ - F u0 φ) :=
    (intervalIntegral.integral_sub
      ((hF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b)
      ((hF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b)).symm
  rw [hsub]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
    (C := ε / (b - a + 1)) (f := fun φ ↦ F u φ - F u0 φ) (fun φ hφ ↦ ?_)
  · rw [Real.norm_eq_abs] at hle
    rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hle
    have h1 : ε / (b - a + 1) * (b - a) < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hba_pos]; nlinarith
    linarith
  · rw [Set.uIoc_of_le hab] at hφ
    have hφ_mem : φ ∈ Set.Icc a b := ⟨hφ.1.le, hφ.2⟩
    have hdist : dist (u, φ) (u0, φ) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
      exact lt_of_lt_of_le hu (min_le_left _ _)
    have hfd := hδ (u, φ) ⟨hu_mem, hφ_mem⟩ (u0, φ) ⟨hu0_mem, hφ_mem⟩ hdist
    simpa [Function.uncurry, Real.dist_eq, Real.norm_eq_abs] using hfd.le

lemma continuous_spherePtS2 : Continuous (fun q : ℝ × ℝ ↦ spherePtS2 q.1 q.2) := by
  refine Continuous.subtype_mk ?_ _
  have hpi : Continuous (fun q : ℝ × ℝ ↦ fun i : Fin 3 ↦ (spherePtVec q.1 q.2) i) := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · change Continuous (fun q : ℝ × ℝ ↦
        Real.sqrt (1 - (max (-1) (min 1 q.1)) ^ 2) * Real.cos q.2)
      exact (Real.continuous_sqrt.comp (continuous_const.sub
        ((continuous_const.max (continuous_const.min continuous_fst)).pow 2))).mul
        (Real.continuous_cos.comp continuous_snd)
    · change Continuous (fun q : ℝ × ℝ ↦
        Real.sqrt (1 - (max (-1) (min 1 q.1)) ^ 2) * Real.sin q.2)
      exact (Real.continuous_sqrt.comp (continuous_const.sub
        ((continuous_const.max (continuous_const.min continuous_fst)).pow 2))).mul
        (Real.continuous_sin.comp continuous_snd)
    · change Continuous (fun q : ℝ × ℝ ↦ max (-1) (min 1 q.1))
      exact continuous_const.max (continuous_const.min continuous_fst)
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp hpi

/-- Rodrigues rotation `rodriguesVec a θ` as a continuous linear map on `Fin 3 → ℝ`. -/
noncomputable def rodriguesPiCLM (a : Sphere2) (θ : ℝ) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ (rodriguesVec a θ (WithLp.toLp 2 v)).ofLp
      map_add' := fun u v ↦ by
        ext i; fin_cases i <;>
          simp only [rodriguesVec, cross3, dot3, mkVec3, PiLp.add_apply, PiLp.smul_apply,
            smul_eq_mul, Pi.add_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> ring
      map_smul' := fun c u ↦ by
        ext i; fin_cases i <;>
          simp only [rodriguesVec, cross3, dot3, mkVec3, PiLp.add_apply, PiLp.smul_apply,
            smul_eq_mul, RingHom.id_apply, Pi.smul_apply, Fin.zero_eta, Fin.mk_one,
            Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> ring }

lemma rodriguesPiCLM_comp_neg (a : Sphere2) (θ : ℝ) (v : Fin 3 → ℝ) :
    rodriguesPiCLM a (-θ) (rodriguesPiCLM a θ v) = v := by
  have ha : a.1 0 ^ 2 + a.1 1 ^ 2 + a.1 2 ^ 2 = 1 := by
    have := norm_sq_vec3 a.1; rw [a.2, one_pow] at this; exact this.symm
  have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  ext i; fin_cases i
  · simp only [rodriguesPiCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, rodriguesVec, cross3, dot3, mkVec3, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, Real.cos_neg, Real.sin_neg, Fin.zero_eta, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    linear_combination
      (v 0 * Real.sin θ ^ 2 +
        (a.1 0 * v 0 + a.1 1 * v 1 + a.1 2 * v 2) * a.1 0 * (1 - Real.cos θ) ^ 2) * ha +
      (v 0 - (a.1 0 * v 0 + a.1 1 * v 1 + a.1 2 * v 2) * a.1 0) * hsc
  · simp only [rodriguesPiCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, rodriguesVec, cross3, dot3, mkVec3, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, Real.cos_neg, Real.sin_neg, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    linear_combination
      (v 1 * Real.sin θ ^ 2 +
        (a.1 0 * v 0 + a.1 1 * v 1 + a.1 2 * v 2) * a.1 1 * (1 - Real.cos θ) ^ 2) * ha +
      (v 1 - (a.1 0 * v 0 + a.1 1 * v 1 + a.1 2 * v 2) * a.1 1) * hsc
  · simp only [rodriguesPiCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, rodriguesVec, cross3, dot3, mkVec3, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, Real.cos_neg, Real.sin_neg, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    linear_combination
      (v 2 * Real.sin θ ^ 2 +
        (a.1 0 * v 0 + a.1 1 * v 1 + a.1 2 * v 2) * a.1 2 * (1 - Real.cos θ) ^ 2) * ha +
      (v 2 - (a.1 0 * v 0 + a.1 1 * v 1 + a.1 2 * v 2) * a.1 2) * hsc

lemma rodriguesPiCLM_injective (a : Sphere2) (θ : ℝ) :
    Function.Injective (rodriguesPiCLM a θ) :=
  Function.LeftInverse.injective (rodriguesPiCLM_comp_neg a θ)

lemma rodriguesPiCLM_euclidNormSq (a : Sphere2) (θ : ℝ) (v : Fin 3 → ℝ) :
    (rodriguesPiCLM a θ v 0) ^ 2 + (rodriguesPiCLM a θ v 1) ^ 2 + (rodriguesPiCLM a θ v 2) ^ 2 =
      (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 := by
  have h1 := rodriguesVec_dot3 a θ (WithLp.toLp 2 v) (WithLp.toLp 2 v)
  unfold dot3 at h1
  change (rodriguesVec a θ (WithLp.toLp 2 v) 0) ^ 2 +
      (rodriguesVec a θ (WithLp.toLp 2 v) 1) ^ 2 +
      (rodriguesVec a θ (WithLp.toLp 2 v) 2) ^ 2 =
    v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2
  linarith

lemma abs_det_rodriguesPiCLM (a : Sphere2) (θ : ℝ) :
    |(rodriguesPiCLM a θ).toLinearMap.det| = 1 := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := LinearMap.toMatrix' (rodriguesPiCLM a θ).toLinearMap
  have hM_orth : Mᵀ * M = 1 := by
    have hdot : ∀ u v : Fin 3 → ℝ,
        ∑ i : Fin 3, rodriguesPiCLM a θ u i * rodriguesPiCLM a θ v i = ∑ i : Fin 3, u i * v i := by
      intro u v
      have h := rodriguesVec_dot3 a θ (WithLp.toLp 2 u) (WithLp.toLp 2 v)
      rw [Fin.sum_univ_three, Fin.sum_univ_three]
      exact h
    ext r c
    have hrc := hdot (Pi.single r 1) (Pi.single c 1)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, M,
      LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe] at hrc ⊢
    rw [hrc]
    simp [Pi.single_apply, eq_comm]
  have hdet_sq : M.det ^ 2 = 1 := by
    calc M.det ^ 2 = Mᵀ.det * M.det := by rw [Matrix.det_transpose, sq]
      _ = (Mᵀ * M).det := (Matrix.det_mul Mᵀ M).symm
      _ = 1 := by rw [hM_orth, Matrix.det_one]
  have hdet_eq : (rodriguesPiCLM a θ).toLinearMap.det = M.det :=
    (LinearMap.det_toMatrix' (rodriguesPiCLM a θ).toLinearMap).symm
  rw [hdet_eq]
  rcases sq_eq_one_iff.mp hdet_sq with h1 | h1 <;> simp [h1]

lemma continuous_rodriguesS2 (a : Sphere2) (θ : ℝ) : Continuous (rodriguesS2 a θ) := by
  refine Continuous.subtype_mk ?_ _
  have h1 : Continuous (fun n : Sphere2 ↦ rodriguesPiCLM a θ n.1.ofLp) :=
    (rodriguesPiCLM a θ).continuous.comp
      ((EuclideanSpace.equiv (Fin 3) ℝ).continuous.comp continuous_subtype_val)
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp h1

/-! ### 2. 3D Spherical-Coordinate Ball Map on `Fin 3 → ℝ` -/

/-- Open Euclidean unit ball in `Fin 3 → ℝ`. -/
def euclidUnitBall : Set (Fin 3 → ℝ) :=
  {x : Fin 3 → ℝ | x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 < 1}

lemma measurableSet_euclidUnitBall : MeasurableSet euclidUnitBall := by
  have hcont : Continuous (fun x : Fin 3 → ℝ ↦ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) :=
    (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)).add ((continuous_apply 2).pow 2)
  exact (isOpen_lt hcont continuous_const).measurableSet

/-- Spherical-coordinate map `(r, u, φ) ↦ (r √(1-u²) cos φ, r √(1-u²) sin φ, r u)` on `Fin 3 → ℝ`. -/
noncomputable def sphereBallMap (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![p 0 * Real.sqrt (1 - p 1 ^ 2) * Real.cos (p 2),
    p 0 * Real.sqrt (1 - p 1 ^ 2) * Real.sin (p 2),
    p 0 * p 1]

/-- Open parameter box `(0, 1) × (-1, 1) × (0, 2π)` in `Fin 3 → ℝ`. -/
def sphereBallBox : Set (Fin 3 → ℝ) :=
  {p : Fin 3 → ℝ | p 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ p 1 ∈ Set.Ioo (-1 : ℝ) 1 ∧
    p 2 ∈ Set.Ioo (0 : ℝ) (2 * Real.pi)}

lemma measurableSet_sphereBallBox : MeasurableSet sphereBallBox :=
  (isOpen_Ioo.preimage (continuous_apply 0)).measurableSet.inter
    ((isOpen_Ioo.preimage (continuous_apply 1)).measurableSet.inter
      (isOpen_Ioo.preimage (continuous_apply 2)).measurableSet)

lemma sphereBallMap_normSq {p : Fin 3 → ℝ} (hu : p 1 ∈ Set.Icc (-1 : ℝ) 1) :
    sphereBallMap p 0 ^ 2 + sphereBallMap p 1 ^ 2 + sphereBallMap p 2 ^ 2 = p 0 ^ 2 := by
  have h1u : 0 ≤ 1 - p 1 ^ 2 := by nlinarith [hu.1, hu.2]
  simp only [sphereBallMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hsc := Real.cos_sq_add_sin_sq (p 2)
  have hrt := Real.sq_sqrt h1u
  linear_combination (p 0 ^ 2 * Real.sqrt (1 - p 1 ^ 2) ^ 2) * hsc + (p 0 ^ 2) * hrt

lemma injOn_sphereBallMap : Set.InjOn sphereBallMap sphereBallBox := by
  intro p hp q hq heq
  have hp_sq := sphereBallMap_normSq (p := p) ⟨hp.2.1.1.le, hp.2.1.2.le⟩
  have hq_sq := sphereBallMap_normSq (p := q) ⟨hq.2.1.1.le, hq.2.1.2.le⟩
  have h0_sq : p 0 ^ 2 = q 0 ^ 2 := by rw [← hp_sq, heq, hq_sq]
  have h0 : p 0 = q 0 := by nlinarith [hp.1.1, hq.1.1]
  have h2_eq : p 0 * p 1 = q 0 * q 1 := by
    have := congr_fun heq 2
    simpa [sphereBallMap] using this
  have h1 : p 1 = q 1 := mul_left_cancel₀ hp.1.1.ne' (by rw [h2_eq, h0])
  have hrad_pos : 0 < p 0 * Real.sqrt (1 - p 1 ^ 2) :=
    mul_pos hp.1.1 (Real.sqrt_pos.mpr (by nlinarith [hp.2.1.1, hp.2.1.2]))
  have hcos : Real.cos (p 2) = Real.cos (q 2) := by
    have := congr_fun heq 0
    simp only [sphereBallMap, Matrix.cons_val_zero] at this
    rw [h0, h1] at this
    exact mul_left_cancel₀ (by rw [← h0, ← h1]; exact hrad_pos.ne') this
  have hsin : Real.sin (p 2) = Real.sin (q 2) := by
    have := congr_fun heq 1
    simp only [sphereBallMap, Matrix.cons_val_one] at this
    rw [h0, h1] at this
    exact mul_left_cancel₀ (by rw [← h0, ← h1]; exact hrad_pos.ne') this
  have hexp : Complex.exp (((p 2 - q 2 : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.exp_mul_I, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      hcos, hsin, div_self]
    rw [Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I]
    exact Complex.exp_ne_zero _
  rw [Complex.exp_eq_one_iff] at hexp
  obtain ⟨k, hk⟩ := hexp
  have hk_real : p 2 - q 2 = (k : ℝ) * (2 * Real.pi) := by
    have him := congr_arg Complex.im hk
    simp at him
    linarith
  have hk0 : k = 0 := by
    have hlt : -(2 * Real.pi) < p 2 - q 2 := by linarith [hp.2.2.1, hq.2.2.2]
    have hgt : p 2 - q 2 < 2 * Real.pi := by linarith [hp.2.2.2, hq.2.2.1]
    have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hk_lt1 : (k : ℝ) < 1 := by nlinarith
    have hk_gtm1 : (-1 : ℝ) < (k : ℝ) := by nlinarith
    have h1' : k < 1 := by exact_mod_cast hk_lt1
    have h2' : -1 < k := by exact_mod_cast hk_gtm1
    omega
  have h2 : p 2 = q 2 := by rw [hk0] at hk_real; simp at hk_real; linarith
  ext i; fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- Jacobian matrix of `sphereBallMap` at `p = (r, u, φ)` with `s = √(1 - u²)`. -/
noncomputable def sphereBallJacMat (p : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let r := p 0
  let u := p 1
  let φ := p 2
  let s := Real.sqrt (1 - u ^ 2)
  ![![s * Real.cos φ, -r * (u / s) * Real.cos φ, -r * s * Real.sin φ],
    ![s * Real.sin φ, -r * (u / s) * Real.sin φ,  r * s * Real.cos φ],
    ![u,               r,                          0]]

lemma det_sphereBallJacMat {p : Fin 3 → ℝ} (hu : p 1 ∈ Set.Ioo (-1 : ℝ) 1) :
    (sphereBallJacMat p).det = -(p 0) ^ 2 := by
  have h1u : 0 < 1 - p 1 ^ 2 := by nlinarith [hu.1, hu.2]
  have hs_pos : 0 < Real.sqrt (1 - p 1 ^ 2) := Real.sqrt_pos.mpr h1u
  have hs_ne : Real.sqrt (1 - p 1 ^ 2) ≠ 0 := hs_pos.ne'
  have hs_sq : Real.sqrt (1 - p 1 ^ 2) ^ 2 = 1 - p 1 ^ 2 := Real.sq_sqrt h1u.le
  have hsc : Real.cos (p 2) ^ 2 + Real.sin (p 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (p 2)
  rw [Matrix.det_fin_three]
  simp only [sphereBallJacMat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val]
  field_simp [hs_ne]
  linear_combination (-(p 0 ^ 2 * Real.sqrt (1 - p 1 ^ 2) ^ 2) - p 0 ^ 2 * p 1 ^ 2) * hsc -
    p 0 ^ 2 * hs_sq

/-- Jacobian as a continuous linear map `(Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)`. -/
noncomputable def sphereBallFDeriv (p : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  (Matrix.toLin' (sphereBallJacMat p)).toContinuousLinearMap

lemma det_sphereBallFDeriv {p : Fin 3 → ℝ} (hu : p 1 ∈ Set.Ioo (-1 : ℝ) 1) :
    (sphereBallFDeriv p).toLinearMap.det = -(p 0) ^ 2 := by
  change (Matrix.toLin' (sphereBallJacMat p)).det = -(p 0) ^ 2
  rw [LinearMap.det_toLin']
  exact det_sphereBallJacMat hu

lemma hasFDerivAt_sphereBallMap {p : Fin 3 → ℝ} (hp : p ∈ sphereBallBox) :
    HasFDerivAt sphereBallMap (sphereBallFDeriv p) p := by
  have h1u : 0 < 1 - p 1 ^ 2 := by nlinarith [hp.2.1.1, hp.2.1.2]
  have hs_pos : 0 < Real.sqrt (1 - p 1 ^ 2) := Real.sqrt_pos.mpr h1u
  let proj0 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)
  let proj1 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)
  let proj2 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)
  have h0 : HasFDerivAt (fun q : Fin 3 → ℝ ↦ q 0) proj0 p := hasFDerivAt_apply (0 : Fin 3) p
  have h1 : HasFDerivAt (fun q : Fin 3 → ℝ ↦ q 1) proj1 p := hasFDerivAt_apply (1 : Fin 3) p
  have h2 : HasFDerivAt (fun q : Fin 3 → ℝ ↦ q 2) proj2 p := hasFDerivAt_apply (2 : Fin 3) p
  have hsqrt : HasFDerivAt (fun q : Fin 3 → ℝ ↦ Real.sqrt (1 - q 1 ^ 2))
      ((-p 1 / Real.sqrt (1 - p 1 ^ 2)) • proj1) p := by
    have hd : HasDerivAt (fun u : ℝ ↦ Real.sqrt (1 - u ^ 2))
        (-p 1 / Real.sqrt (1 - p 1 ^ 2)) (p 1) := by
      have hsub : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2) (-2 * p 1) (p 1) := by
        have h := (hasDerivAt_const (p 1) (1 : ℝ)).sub ((hasDerivAt_id' (p 1)).pow 2)
        convert h using 1; ring
      have hrt := hsub.sqrt h1u.ne'
      convert hrt using 1; field_simp [hs_pos.ne']
    have hcomp := hd.hasFDerivAt.comp p h1
    have hdeq : (ContinuousLinearMap.toSpanSingleton ℝ (-p 1 / Real.sqrt (1 - p 1 ^ 2))).comp proj1 =
        (-p 1 / Real.sqrt (1 - p 1 ^ 2)) • proj1 := by
      ext v; simp [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]; ring
    rw [hdeq] at hcomp
    exact hcomp
  have hcos : HasFDerivAt (fun q : Fin 3 → ℝ ↦ Real.cos (q 2))
      ((-Real.sin (p 2)) • proj2) p := by
    have hcomp := (Real.hasDerivAt_cos (p 2)).hasFDerivAt.comp p h2
    have hdeq : (ContinuousLinearMap.toSpanSingleton ℝ (-Real.sin (p 2))).comp proj2 =
        (-Real.sin (p 2)) • proj2 := by
      ext v; simp [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]; ring
    rw [hdeq] at hcomp
    exact hcomp
  have hsin : HasFDerivAt (fun q : Fin 3 → ℝ ↦ Real.sin (q 2))
      ((Real.cos (p 2)) • proj2) p := by
    have hcomp := (Real.hasDerivAt_sin (p 2)).hasFDerivAt.comp p h2
    have hdeq : (ContinuousLinearMap.toSpanSingleton ℝ (Real.cos (p 2))).comp proj2 =
        (Real.cos (p 2)) • proj2 := by
      ext v; simp [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]; ring
    rw [hdeq] at hcomp
    exact hcomp
  have hc0 := (h0.mul hsqrt).mul hcos
  have hc1 := (h0.mul hsqrt).mul hsin
  have hc2 := h0.mul h1
  let f' : Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ :=
    fun i ↦ (ContinuousLinearMap.proj (R := ℝ) i).comp (sphereBallFDeriv p)
  have hpi : HasFDerivAt sphereBallMap (ContinuousLinearMap.pi f') p := by
    rw [hasFDerivAt_pi]
    intro i; fin_cases i
    · have hfeq : (fun q : Fin 3 → ℝ ↦ sphereBallMap q (0 : Fin 3)) =
          ((fun q : Fin 3 → ℝ ↦ q 0) * fun q : Fin 3 → ℝ ↦ Real.sqrt (1 - q 1 ^ 2)) *
            fun q : Fin 3 → ℝ ↦ Real.cos (q 2) := by
        funext q; simp [sphereBallMap]
      have hdeq : f' (0 : Fin 3) =
          (((fun q : Fin 3 → ℝ ↦ q 0) * fun q : Fin 3 → ℝ ↦ Real.sqrt (1 - q 1 ^ 2)) p •
              (-Real.sin (p 2)) • proj2 +
            Real.cos (p 2) •
              (p 0 • (-p 1 / Real.sqrt (1 - p 1 ^ 2)) • proj1 +
                Real.sqrt (1 - p 1 ^ 2) • proj0)) := by
        ext v
        simp only [f', proj0, proj1, proj2, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.proj_apply, ContinuousLinearMap.add_apply,
          ContinuousLinearMap.smul_apply, Pi.mul_apply, smul_eq_mul,
          sphereBallFDeriv, LinearMap.coe_toContinuousLinearMap']
        rw [Matrix.toLin'_apply]
        simp only [sphereBallJacMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        field_simp [hs_pos.ne']
        ring
      change HasFDerivAt (fun q : Fin 3 → ℝ ↦ sphereBallMap q (0 : Fin 3)) (f' (0 : Fin 3)) p
      rw [hfeq, hdeq]; exact hc0
    · have hfeq : (fun q : Fin 3 → ℝ ↦ sphereBallMap q (1 : Fin 3)) =
          ((fun q : Fin 3 → ℝ ↦ q 0) * fun q : Fin 3 → ℝ ↦ Real.sqrt (1 - q 1 ^ 2)) *
            fun q : Fin 3 → ℝ ↦ Real.sin (q 2) := by
        funext q; simp [sphereBallMap]
      have hdeq : f' (1 : Fin 3) =
          (((fun q : Fin 3 → ℝ ↦ q 0) * fun q : Fin 3 → ℝ ↦ Real.sqrt (1 - q 1 ^ 2)) p •
              (Real.cos (p 2)) • proj2 +
            Real.sin (p 2) •
              (p 0 • (-p 1 / Real.sqrt (1 - p 1 ^ 2)) • proj1 +
                Real.sqrt (1 - p 1 ^ 2) • proj0)) := by
        ext v
        simp only [f', proj0, proj1, proj2, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.proj_apply, ContinuousLinearMap.add_apply,
          ContinuousLinearMap.smul_apply, Pi.mul_apply, smul_eq_mul,
          sphereBallFDeriv, LinearMap.coe_toContinuousLinearMap']
        rw [Matrix.toLin'_apply]
        simp only [sphereBallJacMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        field_simp [hs_pos.ne']
        ring
      change HasFDerivAt (fun q : Fin 3 → ℝ ↦ sphereBallMap q (1 : Fin 3)) (f' (1 : Fin 3)) p
      rw [hfeq, hdeq]; exact hc1
    · have hfeq : (fun q : Fin 3 → ℝ ↦ sphereBallMap q (2 : Fin 3)) =
          (fun q : Fin 3 → ℝ ↦ q 0) * fun q : Fin 3 → ℝ ↦ q 1 := by
        funext q; simp [sphereBallMap]
      have hdeq : f' (2 : Fin 3) = p 0 • proj1 + p 1 • proj0 := by
        ext v
        simp only [f', proj0, proj1, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.proj_apply, ContinuousLinearMap.add_apply,
          ContinuousLinearMap.smul_apply, smul_eq_mul,
          sphereBallFDeriv, LinearMap.coe_toContinuousLinearMap']
        rw [Matrix.toLin'_apply]
        simp only [sphereBallJacMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring
      change HasFDerivAt (fun q : Fin 3 → ℝ ↦ sphereBallMap q (2 : Fin 3)) (f' (2 : Fin 3)) p
      rw [hfeq, hdeq]; exact hc2
  convert hpi using 1
  ext v i; simp [f']

lemma sphereBallMap_image_ae_eq_ball :
    sphereBallMap '' sphereBallBox =ᵐ[volume] euclidUnitBall := by
  have hsub : sphereBallMap '' sphereBallBox ⊆ euclidUnitBall := by
    rintro _ ⟨p, hp, rfl⟩
    change sphereBallMap p 0 ^ 2 + sphereBallMap p 1 ^ 2 + sphereBallMap p 2 ^ 2 < 1
    rw [sphereBallMap_normSq ⟨hp.2.1.1.le, hp.2.1.2.le⟩]
    nlinarith [hp.1.1, hp.1.2]
  have hnull : volume ({y : Fin 3 → ℝ | y 1 = 0} : Set (Fin 3 → ℝ)) = 0 := by
    let K : Submodule ℝ (Fin 3 → ℝ) := LinearMap.ker (LinearMap.proj (R := ℝ) (1 : Fin 3))
    have hK_ne : K ≠ ⊤ := by
      intro htop
      have hmem : (![0, 1, 0] : Fin 3 → ℝ) ∈ K := by rw [htop]; trivial
      have h0 : (![0, 1, 0] : Fin 3 → ℝ) 1 = 0 := hmem
      norm_num at h0
    have hset : ({y : Fin 3 → ℝ | y 1 = 0} : Set (Fin 3 → ℝ)) = (K : Set (Fin 3 → ℝ)) := rfl
    rw [hset]
    exact Measure.addHaar_submodule volume K hK_ne
  have hdiff : euclidUnitBall \ sphereBallMap '' sphereBallBox ⊆ {y : Fin 3 → ℝ | y 1 = 0} := by
    intro y ⟨hyB, hyNot⟩
    by_contra hy1
    apply hyNot
    have hy_sq_lt : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 < 1 := hyB
    have hr_sq_pos : 0 < y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
      nlinarith [sq_pos_of_ne_zero hy1, sq_nonneg (y 0), sq_nonneg (y 2)]
    set r : ℝ := Real.sqrt (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hr_sq_pos
    have hr_sq : r ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := Real.sq_sqrt hr_sq_pos.le
    have hr_lt1 : r < 1 := by nlinarith [hr_sq, hy_sq_lt, hr_pos]
    set u : ℝ := y 2 / r
    have hu_lt : u ^ 2 < 1 := by
      have hxy : 0 < y 0 ^ 2 + y 1 ^ 2 := by nlinarith [sq_pos_of_ne_zero hy1, sq_nonneg (y 0)]
      have h1 : y 2 ^ 2 < r ^ 2 := by linarith
      rw [show u ^ 2 = y 2 ^ 2 / r ^ 2 by dsimp [u]; ring]
      exact (div_lt_one (sq_pos_of_pos hr_pos)).mpr h1
    have hu_mem : u ∈ Set.Ioo (-1 : ℝ) 1 := by constructor <;> nlinarith
    have h1u_pos : 0 < 1 - u ^ 2 := by linarith
    set s : ℝ := Real.sqrt (1 - u ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr h1u_pos
    have hrs_pos : 0 < r * s := mul_pos hr_pos hs_pos
    let z : ℂ := ⟨y 0 / (r * s), y 1 / (r * s)⟩
    have hz_norm : ‖z‖ = 1 := by
      have hsq : ‖z‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        dsimp [z]
        have hs_sq : s ^ 2 = 1 - u ^ 2 := Real.sq_sqrt h1u_pos.le
        have h1 : (r * s) ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
          have : r ^ 2 * (1 - u ^ 2) = r ^ 2 - y 2 ^ 2 := by
            dsimp [u]; field_simp [hr_pos.ne']
          nlinarith [hs_sq, hr_sq]
        field_simp [hrs_pos.ne']
        nlinarith [h1]
      nlinarith [norm_nonneg z]
    have hz_ne : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hz_norm; norm_num at hz_norm
    let φ : ℝ := if 0 < y 1 then Complex.arg z else Complex.arg z + 2 * Real.pi
    have hφ_mem : φ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) := by
      dsimp [φ]
      split_ifs with hy1p
      · have hsin_pos : 0 < Real.sin (Complex.arg z) := by
          rw [Complex.sin_arg, hz_norm, div_one]; exact div_pos hy1p hrs_pos
        have harg_pos : 0 < Complex.arg z := by
          by_contra hle
          have hnonpos : Real.sin (Complex.arg z) ≤ 0 :=
            Real.sin_nonpos_of_nonpos_of_neg_pi_le (le_of_not_gt hle) (Complex.neg_pi_lt_arg z).le
          linarith
        exact ⟨harg_pos, lt_of_le_of_lt (Complex.arg_le_pi z) (by linarith [Real.pi_pos])⟩
      · have hy1n : y 1 < 0 := lt_of_le_of_ne (le_of_not_gt hy1p) hy1
        have hsin_neg : Real.sin (Complex.arg z) < 0 := by
          rw [Complex.sin_arg, hz_norm, div_one]; exact div_neg_of_neg_of_pos hy1n hrs_pos
        have harg_neg : Complex.arg z < 0 := by
          by_contra hge
          have hnonneg : 0 ≤ Real.sin (Complex.arg z) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (le_of_not_gt hge) (Complex.arg_le_pi z)
          linarith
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
    refine ⟨![r, u, φ], ⟨⟨hr_pos, hr_lt1⟩, hu_mem, hφ_mem⟩, ?_⟩
    ext i; fin_cases i
    · simp only [sphereBallMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      change r * s * Real.cos φ = y 0
      rw [hcos, mul_div_cancel₀ _ hrs_pos.ne']
    · simp only [sphereBallMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      change r * s * Real.sin φ = y 1
      rw [hsin, mul_div_cancel₀ _ hrs_pos.ne']
    · simp only [sphereBallMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      change r * u = y 2
      dsimp [u]; exact mul_div_cancel₀ _ hr_pos.ne'
  rw [MeasureTheory.ae_eq_set]
  exact ⟨by rw [Set.diff_eq_empty.mpr hsub, measure_empty], measure_mono_null hdiff hnull⟩

/-! ### 3. Ball Integral Identity and SO(3)-Invariance -/

/-- Measure-preserving equivalence `(Fin 3 → ℝ) ≃ᵐ ℝ × (ℝ × ℝ)` sending `v ↦ (v 0, (v 1, v 2))`. -/
noncomputable def fin3MeasEquivProd : (Fin 3 → ℝ) ≃ᵐ ℝ × (ℝ × ℝ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).trans
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.finTwoArrow))

lemma fin3MeasEquivProd_apply (v : Fin 3 → ℝ) :
    fin3MeasEquivProd v = (v 0, (v 1, v 2)) := rfl

lemma measurePreserving_fin3MeasEquivProd :
    MeasurePreserving fin3MeasEquivProd volume volume :=
  (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).trans
    ((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ))

/-- Radial extension of `F : Sphere2 → ℝ` to `Fin 3 → ℝ` (set to `0` at the origin). -/
noncomputable def radialExt (F : Sphere2 → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  if h : WithLp.toLp 2 x = 0 then 0
  else F ⟨‖WithLp.toLp 2 x‖⁻¹ • WithLp.toLp 2 x, by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩

/-- The 3D Euclidean unit-ball integral of `radialExt F` equals `(4π / 3) * sphereNormIntegral F`. -/
lemma ball_integral_eq_sphereNormIntegral {F : Sphere2 → ℝ} (hF : Continuous F) :
    ∫ x in euclidUnitBall, radialExt F x = (4 * Real.pi / 3) * sphereNormIntegral F := by
  rw [← setIntegral_congr_set sphereBallMap_image_ae_eq_ball]
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_sphereBallBox
    (fun p hp ↦ (hasFDerivAt_sphereBallMap hp).hasFDerivWithinAt) injOn_sphereBallMap (radialExt F)]
  have hcongr : ∫ p in sphereBallBox,
      |(sphereBallFDeriv p).toLinearMap.det| • radialExt F (sphereBallMap p) =
      ∫ p in sphereBallBox, (p 0) ^ 2 * F (spherePtS2 (p 1) (p 2)) := by
    refine setIntegral_congr_fun measurableSet_sphereBallBox fun p hp ↦ ?_
    rw [det_sphereBallFDeriv hp.2.1, abs_neg, abs_of_nonneg (sq_nonneg (p 0)), smul_eq_mul]
    have hnorm : ‖WithLp.toLp 2 (sphereBallMap p)‖ = p 0 := by
      have hsq : ‖WithLp.toLp 2 (sphereBallMap p)‖ ^ 2 = p 0 ^ 2 := by
        rw [norm_sq_vec3]; exact sphereBallMap_normSq ⟨hp.2.1.1.le, hp.2.1.2.le⟩
      nlinarith [norm_nonneg (WithLp.toLp 2 (sphereBallMap p)), hp.1.1]
    have hne : WithLp.toLp 2 (sphereBallMap p) ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hnorm; linarith [hp.1.1]
    have hpt : (⟨‖WithLp.toLp 2 (sphereBallMap p)‖⁻¹ • WithLp.toLp 2 (sphereBallMap p), by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]⟩ : Sphere2) =
        spherePtS2 (p 1) (p 2) := by
      apply Subtype.ext; ext i
      change ‖WithLp.toLp 2 (sphereBallMap p)‖⁻¹ * sphereBallMap p i = (spherePtS2 (p 1) (p 2)).1 i
      rw [hnorm]
      have hclamp : max (-1 : ℝ) (min 1 (p 1)) = p 1 := by
        rw [min_eq_right hp.2.1.2.le, max_eq_right hp.2.1.1.le]
      fin_cases i <;>
        simp only [sphereBallMap, spherePtS2, spherePtVec, mkVec3, hclamp,
          Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      · field_simp [hp.1.1.ne']
      · field_simp [hp.1.1.ne']
      · field_simp [hp.1.1.ne']
    unfold radialExt
    rw [dif_neg hne, hpt]
  rw [hcongr]
  let sProd : Set (ℝ × (ℝ × ℝ)) :=
    Set.Ioo (0 : ℝ) 1 ×ˢ (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi))
  have hpre : fin3MeasEquivProd ⁻¹' sProd = sphereBallBox := by
    ext p; simp [sProd, sphereBallBox, fin3MeasEquivProd_apply]
  have hpush := measurePreserving_fin3MeasEquivProd.setIntegral_preimage_emb
    fin3MeasEquivProd.measurableEmbedding
    (fun q : ℝ × (ℝ × ℝ) ↦ q.1 ^ 2 * F (spherePtS2 q.2.1 q.2.2)) sProd
  rw [hpre] at hpush
  have hpush_lhs : ∫ p in sphereBallBox, p 0 ^ 2 * F (spherePtS2 (p 1) (p 2)) =
      ∫ q in sProd, q.1 ^ 2 * F (spherePtS2 q.2.1 q.2.2) := by
    rw [← hpush]
    refine setIntegral_congr_fun measurableSet_sphereBallBox fun p _ ↦ ?_
    simp [fin3MeasEquivProd_apply]
  rw [hpush_lhs]
  have hF_pt_cont : Continuous (fun q : ℝ × ℝ ↦ F (spherePtS2 q.1 q.2)) :=
    hF.comp continuous_spherePtS2
  have hint_prod : IntegrableOn (fun q : ℝ × (ℝ × ℝ) ↦ q.1 ^ 2 * F (spherePtS2 q.2.1 q.2.2))
      sProd (volume.prod volume) := by
    have hcont : Continuous (fun q : ℝ × (ℝ × ℝ) ↦ q.1 ^ 2 * F (spherePtS2 q.2.1 q.2.2)) :=
      (continuous_fst.pow 2).mul (hF_pt_cont.comp continuous_snd)
    have hsub : sProd ⊆ Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
      Set.prod_mono Set.Ioo_subset_Icc_self
        (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
    exact (hcont.continuousOn.integrableOn_compact
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).mono_set hsub
  change ∫ q in Set.Ioo (0 : ℝ) 1 ×ˢ (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi)),
    q.1 ^ 2 * F (spherePtS2 q.2.1 q.2.2) ∂(volume.prod volume) =
    (4 * Real.pi / 3) * sphereNormIntegral F
  rw [MeasureTheory.setIntegral_prod _ hint_prod]
  have hinner_int : IntegrableOn (fun q : ℝ × ℝ ↦ F (spherePtS2 q.1 q.2))
      (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi)) (volume.prod volume) :=
    (hF_pt_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
  simp_rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_mul_const]
  have hinner_eq : ∫ q in Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi),
      F (spherePtS2 q.1 q.2) ∂(volume.prod volume) =
      ∫ u in Set.Ioo (-1 : ℝ) 1, ∫ φ in Set.Ioo (0 : ℝ) (2 * Real.pi), F (spherePtS2 u φ) :=
    MeasureTheory.setIntegral_prod _ hinner_int
  change (∫ r in Set.Ioo (0 : ℝ) 1, r ^ 2) *
      (∫ q in Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi),
        F (spherePtS2 q.1 q.2) ∂(volume.prod volume)) =
    (4 * Real.pi / 3) * sphereNormIntegral F
  rw [hinner_eq]
  rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
  rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
  have hinner_ioc : ∀ u : ℝ,
      ∫ φ in Set.Ioo (0 : ℝ) (2 * Real.pi), F (spherePtS2 u φ) =
        ∫ φ in (0 : ℝ)..(2 * Real.pi), F (spherePtS2 u φ) := fun u ↦ by
    rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  simp_rw [hinner_ioc]
  rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hr2 : ∫ r in (0 : ℝ)..1, r ^ 2 = 1 / 3 := by
    rw [integral_pow]; norm_num
  rw [hr2]
  unfold sphereNormIntegral
  field_simp [Real.pi_ne_zero]

/-- `SO(3)`-invariance of `sphereNormIntegral`. -/
theorem sphereNormIntegral_rodriguesS2 (a : Sphere2) (θ : ℝ)
    {F : Sphere2 → ℝ} (hF : Continuous F) :
    sphereNormIntegral (fun n ↦ F (rodriguesS2 a θ n)) = sphereNormIntegral F := by
  have hF_rot : Continuous (fun n : Sphere2 ↦ F (rodriguesS2 a θ n)) :=
    hF.comp (continuous_rodriguesS2 a θ)
  have h1 := ball_integral_eq_sphereNormIntegral hF_rot
  have h2 := ball_integral_eq_sphereNormIntegral hF
  have himgB : rodriguesPiCLM a θ '' euclidUnitBall = euclidUnitBall := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      change (rodriguesPiCLM a θ x 0) ^ 2 + (rodriguesPiCLM a θ x 1) ^ 2 +
        (rodriguesPiCLM a θ x 2) ^ 2 < 1
      rw [rodriguesPiCLM_euclidNormSq]; exact hx
    · intro hy
      refine ⟨rodriguesPiCLM a (-θ) y, ?_, ?_⟩
      · change (rodriguesPiCLM a (-θ) y 0) ^ 2 + (rodriguesPiCLM a (-θ) y 1) ^ 2 +
          (rodriguesPiCLM a (-θ) y 2) ^ 2 < 1
        rw [rodriguesPiCLM_euclidNormSq]; exact hy
      · simpa using rodriguesPiCLM_comp_neg a (-θ) y
  have hcov : ∫ x in euclidUnitBall, radialExt F x =
      ∫ x in euclidUnitBall, radialExt F (rodriguesPiCLM a θ x) := by
    conv_lhs => rw [← himgB]
    rw [integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_euclidUnitBall
      (fun x _ ↦ (rodriguesPiCLM a θ).hasFDerivAt.hasFDerivWithinAt)
      (rodriguesPiCLM_injective a θ).injOn (radialExt F)]
    simp [abs_det_rodriguesPiCLM]
  have heq : ∫ x in euclidUnitBall, radialExt (fun n ↦ F (rodriguesS2 a θ n)) x =
      ∫ x in euclidUnitBall, radialExt F (rodriguesPiCLM a θ x) := by
    refine setIntegral_congr_fun measurableSet_euclidUnitBall fun x _ ↦ ?_
    unfold radialExt
    have hnorm_eq : ‖WithLp.toLp 2 (rodriguesPiCLM a θ x)‖ = ‖WithLp.toLp 2 x‖ := by
      have hsq : ‖WithLp.toLp 2 (rodriguesPiCLM a θ x)‖ ^ 2 = ‖WithLp.toLp 2 x‖ ^ 2 := by
        rw [norm_sq_vec3, norm_sq_vec3]
        exact rodriguesPiCLM_euclidNormSq a θ x
      nlinarith [norm_nonneg (WithLp.toLp 2 (rodriguesPiCLM a θ x)), norm_nonneg (WithLp.toLp 2 x)]
    by_cases hx : WithLp.toLp 2 x = 0
    · have hRx : WithLp.toLp 2 (rodriguesPiCLM a θ x) = 0 := by
        rw [← norm_eq_zero, hnorm_eq, hx, norm_zero]
      rw [dif_pos hx, dif_pos hRx]
    · have hRx : WithLp.toLp 2 (rodriguesPiCLM a θ x) ≠ 0 := by
        intro h0; exact hx (norm_eq_zero.mp (by rw [← hnorm_eq, h0, norm_zero]))
      rw [dif_neg hx, dif_neg hRx]
      dsimp only
      congr 1; apply Subtype.ext; ext i
      change (rodriguesPiCLM a θ (‖WithLp.toLp 2 x‖⁻¹ • x)) i =
        ‖WithLp.toLp 2 (rodriguesPiCLM a θ x)‖⁻¹ * rodriguesPiCLM a θ x i
      rw [map_smul, hnorm_eq]; rfl
  have hmul : (4 * Real.pi / 3) * sphereNormIntegral (fun n ↦ F (rodriguesS2 a θ n)) =
      (4 * Real.pi / 3) * sphereNormIntegral F := by
    rw [← h1, heq, ← hcov, h2]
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
  have hre := sphereNormIntegral_rodriguesS2 a θ (F := fun n ↦ (F n).re) (Complex.continuous_re.comp hF)
  have him := sphereNormIntegral_rodriguesS2 a θ (F := fun n ↦ (F n).im) (Complex.continuous_im.comp hF)
  have hsplit : ∀ G : Sphere2 → ℂ, Continuous G →
      sphereMuIntegralC twoJ G =
        ((twoJ : ℂ) + 1) * ((sphereNormIntegral (fun n ↦ (G n).re) : ℂ) +
          Complex.I * (sphereNormIntegral (fun n ↦ (G n).im) : ℂ)) := by
    intro G hG
    have hpt_cont : Continuous (fun q : ℝ × ℝ ↦ G (spherePtS2 q.1 q.2)) :=
      hG.comp continuous_spherePtS2
    have hinner : ∀ u : ℝ,
        ∫ φ in (0 : ℝ)..(2 * Real.pi), G (spherePtS2 u φ) =
          ((∫ φ in (0 : ℝ)..(2 * Real.pi), (G (spherePtS2 u φ)).re : ℝ) : ℂ) +
          Complex.I * ((∫ φ in (0 : ℝ)..(2 * Real.pi), (G (spherePtS2 u φ)).im : ℝ) : ℂ) := by
      intro u
      have hu_cont : Continuous (fun φ : ℝ ↦ G (spherePtS2 u φ)) :=
        hpt_cont.comp (continuous_const.prodMk continuous_id)
      have hint := hu_cont.intervalIntegrable (μ := volume) 0 (2 * Real.pi)
      have hre_eq := Complex.reCLM.intervalIntegral_comp_comm hint
      have him_eq := Complex.imCLM.intervalIntegral_comp_comm hint
      apply Complex.ext
      · simp [Complex.reCLM_apply] at hre_eq ⊢; exact hre_eq.symm
      · simp [Complex.imCLM_apply] at him_eq ⊢; exact him_eq.symm
    have houter_re : Continuous (fun u : ℝ ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi), (G (spherePtS2 u φ)).re) :=
      continuous_intervalIntegral_of_continuous (by positivity) (Complex.continuous_re.comp hpt_cont)
    have houter_im : Continuous (fun u : ℝ ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi), (G (spherePtS2 u φ)).im) :=
      continuous_intervalIntegral_of_continuous (by positivity) (Complex.continuous_im.comp hpt_cont)
    unfold sphereMuIntegralC sphereNormIntegral
    simp_rw [hinner]
    have hi1 : IntervalIntegrable
        (fun u : ℝ ↦ ((∫ φ in (0 : ℝ)..(2 * Real.pi), (G (spherePtS2 u φ)).re : ℝ) : ℂ))
        volume (-1) 1 := (Complex.continuous_ofReal.comp houter_re).intervalIntegrable _ _
    have hi2 : IntervalIntegrable
        (fun u : ℝ ↦ Complex.I * ((∫ φ in (0 : ℝ)..(2 * Real.pi), (G (spherePtS2 u φ)).im : ℝ) : ℂ))
        volume (-1) 1 := (continuous_const.mul (Complex.continuous_ofReal.comp houter_im)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul]
    have h1 := Complex.ofRealCLM.intervalIntegral_comp_comm (houter_re.intervalIntegrable (μ := volume) (-1) 1)
    have h2 := Complex.ofRealCLM.intervalIntegral_comp_comm (houter_im.intervalIntegrable (μ := volume) (-1) 1)
    simp only [Complex.ofRealCLM_apply] at h1 h2
    rw [h1, h2]
    push_cast; ring
  have hF_rot : Continuous (fun n : Sphere2 ↦ F (rodriguesS2 a θ n)) :=
    hF.comp (continuous_rodriguesS2 a θ)
  rw [hsplit _ hF_rot, hsplit _ hF, hre, him]

end Hudson
