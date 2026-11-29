/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import ChallengeDefs
import Hudson.Basic
import Hudson.SphereIntegral
import Hudson.KernelsProp22
import Hudson.SU2Group

/-!
# Concrete `GeneralSWKernel SU2 Sphere2 2 su2FundRep`

Constructs a concrete non-vacuity witness for `GeneralSWKernel` on the homogeneous
phase space `M = S² = SU(2)/U(1)` with `d = 2`, the fundamental representation
`su2FundRep : SU2 → U(ℂ²)`, the canonical spin-1/2 Stratonovich–Weyl kernel
`Δ = spinHalfKernel 1`, the invariant measure `sphere2Mu` of total mass `2`
(matching `sphereMuIntegral 1`), and an explicit real-analytic hemisphere chart atlas.
-/

open scoped Matrix BigOperators
open MeasureTheory

namespace Hudson

/-! ### 1. `SU2` Action on `Sphere2` via `su2AdMat` -/

lemma su2AdMat_one : su2AdMat 1 = 1 := by
  have h1 : (1 : SU2).1 = mkVec4 1 0 0 0 := rfl
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [su2AdMat, h1, mkVec4]

lemma su2AdMat_mul (g h : SU2) : su2AdMat (g * h) = su2AdMat g * su2AdMat h := by
  have hmul : (g * h).1 = qmulVec g.1 h.1 := rfl
  ext r c
  fin_cases r <;> fin_cases c <;>
  · simp only [su2AdMat, hmul, qmulVec, mkVec4, Matrix.mul_apply, Matrix.of_apply,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    ring

lemma norm_su2AdMat_mulVec (h : SU2) (v : Vec3) :
    ‖WithLp.toLp 2 (su2AdMat h *ᵥ v.ofLp)‖ = ‖v‖ := by
  have hsq : ‖WithLp.toLp 2 (su2AdMat h *ᵥ v.ofLp)‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.mulVec, dotProduct]
    have horth := su2AdMat_orth h
    have h00 := congr_fun (congr_fun horth 0) 0
    have h11 := congr_fun (congr_fun horth 1) 1
    have h22 := congr_fun (congr_fun horth 2) 2
    have h01 := congr_fun (congr_fun horth 0) 1
    have h02 := congr_fun (congr_fun horth 0) 2
    have h12 := congr_fun (congr_fun horth 1) 2
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      Fin.sum_univ_three, ↓reduceIte, Fin.isValue, Fin.reduceEq] at h00 h11 h22 h01 h02 h12
    simp only [Fin.sum_univ_three]
    linear_combination
      v 0 ^ 2 * h00 + v 1 ^ 2 * h11 + v 2 ^ 2 * h22 +
      2 * v 0 * v 1 * h01 + 2 * v 0 * v 2 * h02 + 2 * v 1 * v 2 * h12
  nlinarith [norm_nonneg (WithLp.toLp 2 (su2AdMat h *ᵥ v.ofLp)), norm_nonneg v]

/-- Canonical `SU(2)` action on `S²` via the `SO(3)` adjoint matrix `su2AdMat`. -/
noncomputable instance : MulAction SU2 Sphere2 where
  smul h n := ⟨WithLp.toLp 2 (su2AdMat h *ᵥ n.1.ofLp), by rw [norm_su2AdMat_mulVec, n.2]⟩
  one_smul n := by
    apply Subtype.ext; ext i
    change (su2AdMat 1 *ᵥ n.1.ofLp) i = n.1 i
    rw [su2AdMat_one, Matrix.one_mulVec]; rfl
  mul_smul g h n := by
    apply Subtype.ext; ext i
    change (su2AdMat (g * h) *ᵥ n.1.ofLp) i = (su2AdMat g *ᵥ (su2AdMat h *ᵥ n.1.ofLp)) i
    rw [su2AdMat_mul, Matrix.mulVec_mulVec]

lemma continuous_su2_smul_sphere2 (g : SU2) : Continuous (fun n : Sphere2 ↦ g • n) := by
  refine Continuous.subtype_mk ?_ _
  have hlin : Continuous (fun v : Vec3 ↦ WithLp.toLp 2 (su2AdMat g *ᵥ v.ofLp)) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp ?_
    refine continuous_pi fun i ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finset_sum _ fun j _ ↦
      continuous_const.mul ((EuclideanSpace.proj j).continuous)
  exact hlin.comp continuous_subtype_val

lemma spinHalfKernel_covariant_su2 (g : SU2) (n : Sphere2) :
    su2FundRep.toFun g * spinHalfKernel 1 n * (su2FundRep.toFun g)ᴴ =
      spinHalfKernel 1 (g • n) := by
  have hJ : ∀ v : Vec3, spinDotJ 1 v =
      ∑ k : Fin 3, (Complex.I * (v k : ℂ)) • su2Gen k := by
    intro v
    unfold spinDotJ
    rw [Fin.sum_univ_three]
    simp only [su2Gen, smul_neg, smul_smul, Complex.I_mul_I, neg_neg, one_smul]
    ext r c
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply]
    ring_nf
    simp only [Complex.I_sq]
    ring
  have hconjJ : su2FundRep.toFun g * spinDotJ 1 n.1 * (su2FundRep.toFun g)ᴴ =
      spinDotJ 1 (g • n).1 := by
    rw [hJ n.1, hJ (g • n).1]
    simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    simp_rw [su2AdMat_conj g]
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.sum_smul]
    congr 1
    change ∑ k : Fin 3, Complex.I * (n.1 k : ℂ) * (su2AdMat g l k : ℂ) =
      Complex.I * (((su2AdMat g *ᵥ n.1.ofLp) l : ℝ) : ℂ)
    simp only [Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  unfold spinHalfKernel
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, (su2FundRep.unitary' g).1, hconjJ]

/-! ### 2. Invariant Measure `sphere2Mu` Matching `sphereMuIntegral 1` -/

/-- Projection from `ℝ³` to `S²` (sending `0` to `ezS2`). -/
noncomputable def projS2 (x : Vec3) : Sphere2 :=
  if h : x = 0 then ezS2
  else ⟨‖x‖⁻¹ • x, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩

lemma projS2_val_of_ne_zero {x : Vec3} (hx : x ≠ 0) : (projS2 x).1 = ‖x‖⁻¹ • x := by
  simp [projS2, hx]

lemma continuousOn_projS2 : ContinuousOn projS2 {x : Vec3 | x ≠ 0} := by
  have hcont : ContinuousOn (fun x : Vec3 ↦ ‖x‖⁻¹ • x) {x : Vec3 | x ≠ 0} :=
    (continuousOn_norm.inv₀ fun x hx ↦ norm_ne_zero_iff.mpr hx).smul continuousOn_id
  rw [continuousOn_iff_continuous_restrict]
  refine Continuous.subtype_mk ?_ _
  have heq : (fun x : {x : Vec3 | x ≠ 0} ↦ (projS2 x.1).1) =
      (fun x : {x : Vec3 | x ≠ 0} ↦ ‖x.1‖⁻¹ • x.1) := by
    ext ⟨x, hx⟩ i; simp [projS2_val_of_ne_zero hx]
  rw [heq]
  exact hcont.restrict

lemma measurable_projS2 : Measurable projS2 := by
  have hopen : IsOpen ({x : Vec3 | x ≠ 0} : Set Vec3) := isOpen_ne
  refine measurable_of_isOpen fun U hU ↦ ?_
  have hsplit : projS2 ⁻¹' U =
      (projS2 ⁻¹' U ∩ {x : Vec3 | x ≠ 0}) ∪ (projS2 ⁻¹' U ∩ {0}) := by
    ext x; by_cases hx : x = 0 <;> simp [hx]
  rw [hsplit]
  refine MeasurableSet.union ?_ ?_
  · have hopen_inter : IsOpen (projS2 ⁻¹' U ∩ {x : Vec3 | x ≠ 0}) := by
      have := continuousOn_projS2.isOpen_inter_preimage hopen hU
      simpa [Set.inter_comm] using this
    exact hopen_inter.measurableSet
  · by_cases hez : ezS2 ∈ U
    · have : projS2 ⁻¹' U ∩ {0} = {0} := by ext x; simp [projS2, hez]
      rw [this]; exact measurableSet_singleton 0
    · have : projS2 ⁻¹' U ∩ {0} = ∅ := by ext x; simp [projS2, hez]
      rw [this]; exact MeasurableSet.empty

/-- Normalized `SU(2)`-invariant measure on `S²` of total mass `2 = 2j + 1` (`j = 1/2`). -/
noncomputable def sphere2Mu : Measure Sphere2 :=
  ENNReal.ofReal (2 / (4 * Real.pi / 3)) •
    ((volume.restrict (Metric.ball (0 : Vec3) 1)).map projS2)

instance sphere2Mu_isFiniteMeasure : IsFiniteMeasure sphere2Mu := by
  unfold sphere2Mu
  have hfin : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Vec3) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact (ProperSpace.isCompact_closedBall (0 : Vec3) 1).measure_lt_top.trans_le'
          (measure_mono Metric.ball_subset_closedBall)⟩
  haveI : IsFiniteMeasure ((volume.restrict (Metric.ball (0 : Vec3) 1)).map projS2) :=
    Measure.isFiniteMeasure_map _ projS2
  exact Measure.isFiniteMeasure_smul_of_ne_top ENNReal.ofReal_ne_top

instance sphere2Mu_isOpenPosMeasure : Measure.IsOpenPosMeasure sphere2Mu := by
  constructor
  intro U hU hne
  rcases hne with ⟨q, hq⟩
  rw [Metric.isOpen_iff] at hU
  rcases hU q hq with ⟨ε, hε, hball⟩
  set δ : ℝ := min (1 / 4) (ε / 8)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ_le1 : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_le2 : δ ≤ ε / 8 := min_le_right _ _
  set c : Vec3 := (1 / 2 : ℝ) • q.1
  have hc_norm : ‖c‖ = 1 / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), q.2, mul_one]
  have hsub : Metric.ball c δ ⊆ Metric.ball (0 : Vec3) 1 ∩ projS2 ⁻¹' U := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hx_lt : ‖x‖ < 1 := by
      have := norm_le_norm_sub_add x c; linarith
    have hx_gt : 1 / 4 < ‖x‖ := by
      have := norm_sub_norm_le c x; rw [norm_sub_rev] at this; linarith
    have hx_ne : x ≠ 0 := by intro h0; rw [h0, norm_zero] at hx_gt; linarith
    refine ⟨by rw [Metric.mem_ball, dist_zero_right]; exact hx_lt, ?_⟩
    apply hball
    rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm, projS2_val_of_ne_zero hx_ne]
    have hstep : ‖‖x‖⁻¹ • x - q.1‖ = ‖x‖⁻¹ * ‖x - ‖x‖ • q.1‖ := by
      have hpos : (0 : ℝ) < ‖x‖ := by linarith
      rw [← Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), ← norm_smul, smul_sub, smul_smul,
        inv_mul_cancel₀ hpos.ne', one_smul]
    rw [hstep]
    have htri : ‖x - ‖x‖ • q.1‖ ≤ ‖x - c‖ + ‖c - ‖x‖ • q.1‖ := norm_sub_le_norm_sub_add_norm_sub x c _
    have hdiff : ‖c - ‖x‖ • q.1‖ = |1 / 2 - ‖x‖| := by
      change ‖(1 / 2 : ℝ) • q.1 - ‖x‖ • q.1‖ = _
      rw [← sub_smul, norm_smul, q.2, mul_one, Real.norm_eq_abs]
    have habs : |1 / 2 - ‖x‖| ≤ ‖x - c‖ := by
      rw [← hc_norm, abs_sub_comm]; exact abs_norm_sub_norm_le x c
    have h2 : ‖x‖⁻¹ < 4 := by rw [inv_lt_comm₀ (by linarith) (by norm_num)]; linarith
    nlinarith
  have hpos : 0 < volume (Metric.ball c δ) := Metric.measure_ball_pos volume c hδ_pos
  have hc_pos : (0 : ℝ) < 2 / (4 * Real.pi / 3) := by positivity
  rw [sphere2Mu, Measure.smul_apply, smul_eq_mul,
    Measure.map_apply measurable_projS2 hU.measurableSet,
    Measure.restrict_apply (measurable_projS2 hU.measurableSet), Set.inter_comm]
  exact mul_ne_zero (ENNReal.ofReal_pos.mpr hc_pos).ne' (hpos.trans_le (measure_mono hsub)).ne'

lemma integral_sphere2Mu_eq_sphereMuIntegral {F : Sphere2 → ℝ} (hF : Continuous F) :
    ∫ x, F x ∂sphere2Mu = sphereMuIntegral 1 F := by
  have hc_pos : (0 : ℝ) < 2 / (4 * Real.pi / 3) := by positivity
  rw [sphere2Mu, integral_smul_measure, ENNReal.toReal_ofReal hc_pos.le, smul_eq_mul]
  rw [integral_map measurable_projS2.aemeasurable hF.aestronglyMeasurable]
  have hae : (fun x : Vec3 ↦ F (projS2 x)) =ᵐ[volume.restrict (Metric.ball (0 : Vec3) 1)]
      (fun x : Vec3 ↦ if h : x = 0 then (0 : ℝ) else F ⟨‖x‖⁻¹ • x, by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩) := by
    have hzero : volume.restrict (Metric.ball (0 : Vec3) 1) ({0} : Set Vec3) = 0 := by
      rw [Measure.restrict_apply (measurableSet_singleton 0)]
      exact measure_mono_null Set.inter_subset_left (measure_singleton 0)
    filter_upwards [ae_iff.mpr (by simpa [Set.compl_singleton_eq] using hzero)] with x hx
    simp [projS2, hx]
  rw [integral_congr_ae hae, ball_integral_eq_sphereNormIntegral hF]
  unfold sphereMuIntegral
  have hpi : (4 * Real.pi / 3 : ℝ) ≠ 0 := by positivity
  field_simp [hpi]
  norm_num

lemma integral_sphere2Mu_eq_sphereMuIntegralC {F : Sphere2 → ℂ} (hF : Continuous F) :
    ∫ x, F x ∂sphere2Mu = sphereMuIntegralC 1 F := by
  have hint : Integrable F sphere2Mu :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  apply Complex.ext
  · rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hint]
    change ∫ x, (F x).re ∂sphere2Mu = (sphereMuIntegralC 1 F).re
    rw [integral_sphere2Mu_eq_sphereMuIntegral (Complex.continuous_re.comp hF)]
    simp [sphereMuIntegralC]
  · rw [← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hint]
    change ∫ x, (F x).im ∂sphere2Mu = (sphereMuIntegralC 1 F).im
    rw [integral_sphere2Mu_eq_sphereMuIntegral (Complex.continuous_im.comp hF)]
    simp [sphereMuIntegralC]

lemma sphere2Mu_univ : sphere2Mu Set.univ = ENNReal.ofReal (2 : ℝ) := by
  have hreal : sphere2Mu.real Set.univ = 2 := by
    have h1 : ∫ _ : Sphere2, (1 : ℝ) ∂sphere2Mu = sphere2Mu.real Set.univ := by simp
    rw [← h1, integral_sphere2Mu_eq_sphereMuIntegral continuous_const]
    unfold sphereMuIntegral sphereNormIntegral
    have hpi : (4 * Real.pi : ℝ) ≠ 0 := by positivity
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    field_simp [hpi]; ring
  rw [← ENNReal.ofReal_toReal (measure_ne_top sphere2Mu Set.univ)]
  exact congr_arg ENNReal.ofReal hreal

/-! ### 3. Real-Analytic Hemisphere Chart Atlas on `Sphere2` -/

/-- First tangent unit vector `e₁(n₀)` orthogonal to `n₀ ∈ S²`. -/
noncomputable def sphereTan1 (n0 : Sphere2) : Vec3 :=
  let a : Vec3 := if |n0.1 0| ≤ 1 / 2 then mkVec3 1 0 0 else mkVec3 0 1 0
  let v : Vec3 := a - (inner ℝ a n0.1) • n0.1
  ‖v‖⁻¹ • v

/-- Second tangent unit vector `e₂(n₀) = n₀ × e₁(n₀)` completing a right-handed ONB of `ℝ³`. -/
noncomputable def sphereTan2 (n0 : Sphere2) : Vec3 :=
  cross3 n0.1 (sphereTan1 n0)

lemma sphereTan_orthonormal (n0 : Sphere2) :
    ‖sphereTan1 n0‖ = 1 ∧ ‖sphereTan2 n0‖ = 1 ∧
    inner ℝ (sphereTan1 n0) n0.1 = 0 ∧
    inner ℝ (sphereTan2 n0) n0.1 = 0 ∧
    inner ℝ (sphereTan1 n0) (sphereTan2 n0) = 0 := by
  have hn0 : n0.1 0 ^ 2 + n0.1 1 ^ 2 + n0.1 2 ^ 2 = 1 := by
    have := norm_sq_vec3 n0.1; rw [n0.2, one_pow] at this; exact this.symm
  let a : Vec3 := if |n0.1 0| ≤ 1 / 2 then mkVec3 1 0 0 else mkVec3 0 1 0
  let v : Vec3 := a - (inner ℝ a n0.1) • n0.1
  have hv_ne : v ≠ 0 := by
    have ha_norm : ‖a‖ = 1 := by
      dsimp [a]; split_ifs
      · have hsq : ‖mkVec3 1 0 0‖ ^ 2 = 1 := by rw [norm_sq_vec3]; norm_num [mkVec3]
        nlinarith [norm_nonneg (mkVec3 1 0 0)]
      · have hsq : ‖mkVec3 0 1 0‖ ^ 2 = 1 := by rw [norm_sq_vec3]; norm_num [mkVec3]
        nlinarith [norm_nonneg (mkVec3 0 1 0)]
    have hinner_sq : (inner ℝ a n0.1) ^ 2 < 1 := by
      dsimp [a]; split_ifs with h0
      · have h1 : inner ℝ (mkVec3 1 0 0) n0.1 = n0.1 0 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp [dotProduct, Fin.sum_univ_three, mkVec3]
        rw [h1, ← sq_abs]
        have := abs_nonneg (n0.1 0)
        nlinarith
      · have h1 : inner ℝ (mkVec3 0 1 0) n0.1 = n0.1 1 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp [dotProduct, Fin.sum_univ_three, mkVec3]
        rw [h1]
        have hgt : 1 / 2 < |n0.1 0| := not_le.mp h0
        have h0sq : 1 / 4 < n0.1 0 ^ 2 := by rw [← sq_abs]; nlinarith
        nlinarith
    have hv_sq : ‖v‖ ^ 2 = 1 - (inner ℝ a n0.1) ^ 2 := by
      dsimp [v]
      rw [norm_sub_sq_real, ha_norm, norm_smul, n0.2, mul_one, inner_smul_right,
        Real.norm_eq_abs, sq_abs]
      simp only [conj_trivial]; ring
    intro h0; rw [h0, norm_zero] at hv_sq; linarith
  have he1_norm : ‖sphereTan1 n0‖ = 1 := by
    change ‖‖v‖⁻¹ • v‖ = 1
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]
  have he1_orth : inner ℝ (sphereTan1 n0) n0.1 = 0 := by
    change inner ℝ (‖v‖⁻¹ • v) n0.1 = 0
    rw [inner_smul_left]
    have hv_orth : inner ℝ v n0.1 = 0 := by
      dsimp [v]
      rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, n0.2]
      simp
    rw [hv_orth, mul_zero]
  have he1_sq : sphereTan1 n0 0 ^ 2 + sphereTan1 n0 1 ^ 2 + sphereTan1 n0 2 ^ 2 = 1 := by
    have := norm_sq_vec3 (sphereTan1 n0); rw [he1_norm, one_pow] at this; exact this.symm
  have he1_dot : sphereTan1 n0 0 * n0.1 0 + sphereTan1 n0 1 * n0.1 1 + sphereTan1 n0 2 * n0.1 2 = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct] at he1_orth
    simpa [dotProduct, Fin.sum_univ_three, mul_comm] using he1_orth
  have he2_norm : ‖sphereTan2 n0‖ = 1 := by
    have hsq : ‖sphereTan2 n0‖ ^ 2 = 1 := by
      rw [norm_sq_vec3]
      simp only [sphereTan2, cross3, mkVec3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination
        (sphereTan1 n0 0 ^ 2 + sphereTan1 n0 1 ^ 2 + sphereTan1 n0 2 ^ 2) * hn0 +
        he1_sq - he1_dot * (sphereTan1 n0 0 * n0.1 0 + sphereTan1 n0 1 * n0.1 1 + sphereTan1 n0 2 * n0.1 2)
    nlinarith [norm_nonneg (sphereTan2 n0)]
  have he2_orth_n0 : inner ℝ (sphereTan2 n0) n0.1 = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [sphereTan2, cross3, mkVec3, dotProduct, Fin.sum_univ_three, star_trivial,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have he1_orth_e2 : inner ℝ (sphereTan1 n0) (sphereTan2 n0) = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [sphereTan2, cross3, mkVec3, dotProduct, Fin.sum_univ_three, star_trivial,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  exact ⟨he1_norm, he2_norm, he1_orth, he2_orth_n0, he1_orth_e2⟩

lemma vec3_expand_onb (n0 : Sphere2) (x : Vec3) :
    x = inner ℝ x (sphereTan1 n0) • sphereTan1 n0 +
        inner ℝ x (sphereTan2 n0) • sphereTan2 n0 +
        inner ℝ x n0.1 • n0.1 := by
  obtain ⟨he1, he2, he1n, he2n, he12⟩ := sphereTan_orthonormal n0
  let r : Vec3 := x - (inner ℝ x (sphereTan1 n0) • sphereTan1 n0 +
      inner ℝ x (sphereTan2 n0) • sphereTan2 n0 + inner ℝ x n0.1 • n0.1)
  have hr1 : inner ℝ r (sphereTan1 n0) = 0 := by
    dsimp [r]
    rw [inner_sub_left, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
      inner_smul_left, real_inner_self_eq_norm_sq, he1, real_inner_comm (sphereTan2 n0), he12,
      real_inner_comm n0.1, he1n]
    simp
  have hr2 : inner ℝ r (sphereTan2 n0) = 0 := by
    dsimp [r]
    rw [inner_sub_left, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
      inner_smul_left, he12, real_inner_self_eq_norm_sq, he2, real_inner_comm n0.1, he2n]
    simp
  have hr3 : inner ℝ r n0.1 = 0 := by
    dsimp [r]
    rw [inner_sub_left, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
      inner_smul_left, he1n, he2n, real_inner_self_eq_norm_sq, n0.2]
    simp
  have hgram : ‖r‖ ^ 2 = 0 := by
    have hn0 : n0.1 0 ^ 2 + n0.1 1 ^ 2 + n0.1 2 ^ 2 = 1 := by
      have := norm_sq_vec3 n0.1; rw [n0.2, one_pow] at this; exact this.symm
    have he1s : sphereTan1 n0 0 ^ 2 + sphereTan1 n0 1 ^ 2 + sphereTan1 n0 2 ^ 2 = 1 := by
      have := norm_sq_vec3 (sphereTan1 n0); rw [he1, one_pow] at this; exact this.symm
    have he1d : sphereTan1 n0 0 * n0.1 0 + sphereTan1 n0 1 * n0.1 1 + sphereTan1 n0 2 * n0.1 2 = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct] at he1n
      simpa [dotProduct, Fin.sum_univ_three, mul_comm] using he1n
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hr1 hr2 hr3
    simp only [sphereTan2, cross3, mkVec3, dotProduct, Fin.sum_univ_three, star_trivial,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hr1 hr2 hr3
    rw [norm_sq_vec3]
    linear_combination
      (r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2) * (he1s * hn0 - he1d * (sphereTan1 n0 0 * n0.1 0 + sphereTan1 n0 1 * n0.1 1 + sphereTan1 n0 2 * n0.1 2)) +
      (r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2) * (1 - he1s) +
      (r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2) * he1s * (1 - hn0) -
      hr3 * (hr3 * he1s - 2 * hr1 * he1d) - hr1 * hr1 * hn0 - hr2 * hr2
  have hr0 : r = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg r])
  exact sub_eq_zero.mp hr0

lemma norm_sq_onb_comb (n0 : Sphere2) (a b c : ℝ) :
    ‖a • sphereTan1 n0 + b • sphereTan2 n0 + c • n0.1‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  obtain ⟨he1, he2, he1n, he2n, he12⟩ := sphereTan_orthonormal n0
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    real_inner_self_eq_norm_sq, he1, he2, n0.2, he1n, he2n, he12,
    real_inner_comm (sphereTan2 n0) (sphereTan1 n0),
    real_inner_comm n0.1 (sphereTan1 n0),
    real_inner_comm n0.1 (sphereTan2 n0)]
  ring

/-- Open hemisphere real-analytic chart centered at `n₀ ∈ S²`. -/
noncomputable def sphereHemiChart (n0 : Sphere2) : OpenPartialHomeomorph Sphere2 (Fin 2 → ℝ) where
  toFun n := ![inner ℝ n.1 (sphereTan1 n0), inner ℝ n.1 (sphereTan2 n0)]
  invFun y :=
    if h : y 0 ^ 2 + y 1 ^ 2 < 1 then
      ⟨y 0 • sphereTan1 n0 + y 1 • sphereTan2 n0 + Real.sqrt (1 - y 0 ^ 2 - y 1 ^ 2) • n0.1, by
        have hsq : ‖y 0 • sphereTan1 n0 + y 1 • sphereTan2 n0 +
            Real.sqrt (1 - y 0 ^ 2 - y 1 ^ 2) • n0.1‖ ^ 2 = 1 := by
          rw [norm_sq_onb_comb, Real.sq_sqrt (by linarith)]; ring
        nlinarith [norm_nonneg (y 0 • sphereTan1 n0 + y 1 • sphereTan2 n0 +
          Real.sqrt (1 - y 0 ^ 2 - y 1 ^ 2) • n0.1)]⟩
    else n0
  source := {n : Sphere2 | 0 < inner ℝ n.1 n0.1}
  target := {y : Fin 2 → ℝ | y 0 ^ 2 + y 1 ^ 2 < 1}
  map_source' n hn := by
    have hnorm : inner ℝ n.1 (sphereTan1 n0) ^ 2 + inner ℝ n.1 (sphereTan2 n0) ^ 2 +
        inner ℝ n.1 n0.1 ^ 2 = 1 := by
      have hexp := vec3_expand_onb n0 n.1
      have hsq := congr_arg (fun v : Vec3 ↦ ‖v‖ ^ 2) hexp
      rw [n.2, one_pow, norm_sq_onb_comb] at hsq
      exact hsq.symm
    change inner ℝ n.1 (sphereTan1 n0) ^ 2 + inner ℝ n.1 (sphereTan2 n0) ^ 2 < 1
    have hpos : 0 < inner ℝ n.1 n0.1 ^ 2 := sq_pos_of_pos hn
    linarith
  map_target' y hy := by
    obtain ⟨_, _, he1n, he2n, _⟩ := sphereTan_orthonormal n0
    change 0 < inner ℝ (if h : y 0 ^ 2 + y 1 ^ 2 < 1 then _ else n0).1 n0.1
    rw [dif_pos hy]
    dsimp only
    rw [inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left,
      he1n, he2n, real_inner_self_eq_norm_sq, n0.2]
    simp only [conj_trivial, mul_zero, add_zero, zero_add, one_pow, mul_one]
    exact Real.sqrt_pos.mpr (by linarith [hy])
  left_inv' n hn := by
    have hnorm : inner ℝ n.1 (sphereTan1 n0) ^ 2 + inner ℝ n.1 (sphereTan2 n0) ^ 2 +
        inner ℝ n.1 n0.1 ^ 2 = 1 := by
      have hexp := vec3_expand_onb n0 n.1
      have hsq := congr_arg (fun v : Vec3 ↦ ‖v‖ ^ 2) hexp
      rw [n.2, one_pow, norm_sq_onb_comb] at hsq
      exact hsq.symm
    have hlt : inner ℝ n.1 (sphereTan1 n0) ^ 2 + inner ℝ n.1 (sphereTan2 n0) ^ 2 < 1 := by
      have hpos : 0 < inner ℝ n.1 n0.1 ^ 2 := sq_pos_of_pos hn
      linarith
    apply Subtype.ext
    change (if h : inner ℝ n.1 (sphereTan1 n0) ^ 2 + inner ℝ n.1 (sphereTan2 n0) ^ 2 < 1 then _ else n0).1 = n.1
    rw [dif_pos hlt]
    dsimp only
    have hsqrt : Real.sqrt (1 - inner ℝ n.1 (sphereTan1 n0) ^ 2 - inner ℝ n.1 (sphereTan2 n0) ^ 2) =
        inner ℝ n.1 n0.1 := by
      rw [show 1 - inner ℝ n.1 (sphereTan1 n0) ^ 2 - inner ℝ n.1 (sphereTan2 n0) ^ 2 =
        inner ℝ n.1 n0.1 ^ 2 by linarith, Real.sqrt_sq (le_of_lt hn)]
    rw [hsqrt]
    exact (vec3_expand_onb n0 n.1).symm
  right_inv' y hy := by
    obtain ⟨he1, he2, he1n, he2n, he12⟩ := sphereTan_orthonormal n0
    ext i
    change (![inner ℝ (if h : y 0 ^ 2 + y 1 ^ 2 < 1 then _ else n0).1 (sphereTan1 n0),
      inner ℝ (if h : y 0 ^ 2 + y 1 ^ 2 < 1 then _ else n0).1 (sphereTan2 n0)]) i = y i
    rw [dif_pos hy]
    fin_cases i
    · simp only [Matrix.cons_val_zero, inner_add_left, inner_smul_left,
        real_inner_self_eq_norm_sq, he1, real_inner_comm (sphereTan2 n0), he12,
        real_inner_comm n0.1, he1n]
      simp
    · simp only [Matrix.cons_val_one, Matrix.head_cons, inner_add_left, inner_smul_left,
        he12, real_inner_self_eq_norm_sq, he2, real_inner_comm n0.1, he2n]
      simp
  open_source :=
    isOpen_lt continuous_const ((continuous_subtype_val).inner continuous_const)
  open_target :=
    isOpen_lt (((continuous_apply (0 : Fin 2)).pow 2).add ((continuous_apply (1 : Fin 2)).pow 2))
      continuous_const
  continuousOn_toFun := by
    refine Continuous.continuousOn ?_
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact continuous_subtype_val.inner continuous_const
    · exact continuous_subtype_val.inner continuous_const
  continuousOn_invFun := by
    have hcont : ContinuousOn (fun y : Fin 2 → ℝ ↦
        y 0 • sphereTan1 n0 + y 1 • sphereTan2 n0 + Real.sqrt (1 - y 0 ^ 2 - y 1 ^ 2) • n0.1)
        {y : Fin 2 → ℝ | y 0 ^ 2 + y 1 ^ 2 < 1} := by
      refine Continuous.continuousOn ?_
      refine (((continuous_apply 0).smul continuous_const).add
        ((continuous_apply 1).smul continuous_const)).add ?_
      exact (Real.continuous_sqrt.comp ((continuous_const.sub ((continuous_apply 0).pow 2)).sub
        ((continuous_apply 1).pow 2))).smul continuous_const
    rw [continuousOn_iff_continuous_restrict]
    refine Continuous.subtype_mk ?_ _
    have heq : (fun y : {y : Fin 2 → ℝ | y 0 ^ 2 + y 1 ^ 2 < 1} ↦
        (if h : y.1 0 ^ 2 + y.1 1 ^ 2 < 1 then
          (⟨y.1 0 • sphereTan1 n0 + y.1 1 • sphereTan2 n0 +
            Real.sqrt (1 - y.1 0 ^ 2 - y.1 1 ^ 2) • n0.1, _⟩ : Sphere2) else n0).1) =
        (fun y : {y : Fin 2 → ℝ | y 0 ^ 2 + y 1 ^ 2 < 1} ↦
          y.1 0 • sphereTan1 n0 + y.1 1 • sphereTan2 n0 +
          Real.sqrt (1 - y.1 0 ^ 2 - y.1 1 ^ 2) • n0.1) := by
      ext ⟨y, hy⟩ i; simp [hy]
    rw [heq]
    exact hcont.restrict

lemma sphereHemiChart_target_preconnected (n0 : Sphere2) :
    IsPreconnected (sphereHemiChart n0).target := by
  have hconv : Convex ℝ {y : Fin 2 → ℝ | y 0 ^ 2 + y 1 ^ 2 < 1} := by
    intro x hx y hy a b ha hb hab
    change (a * x 0 + b * y 0) ^ 2 + (a * x 1 + b * y 1) ^ 2 < 1
    have h1 : (a * x 0 + b * y 0) ^ 2 ≤ a * x 0 ^ 2 + b * y 0 ^ 2 := by
      have : a * x 0 ^ 2 + b * y 0 ^ 2 - (a * x 0 + b * y 0) ^ 2 = a * b * (x 0 - y 0) ^ 2 := by
        have hba : a = 1 - b := by linarith
        rw [hba]; ring
      nlinarith [mul_nonneg ha hb, sq_nonneg (x 0 - y 0)]
    have h2 : (a * x 1 + b * y 1) ^ 2 ≤ a * x 1 ^ 2 + b * y 1 ^ 2 := by
      have : a * x 1 ^ 2 + b * y 1 ^ 2 - (a * x 1 + b * y 1) ^ 2 = a * b * (x 1 - y 1) ^ 2 := by
        have hba : a = 1 - b := by linarith
        rw [hba]; ring
      nlinarith [mul_nonneg ha hb, sq_nonneg (x 1 - y 1)]
    have hlt : a * (x 0 ^ 2 + x 1 ^ 2) + b * (y 0 ^ 2 + y 1 ^ 2) < 1 := by
      by_cases ha0 : a = 0
      · have hb1 : b = 1 := by linarith
        rw [ha0, hb1]; linarith [hy]
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        nlinarith [hx, hy]
    linarith
  exact hconv.isPreconnected

lemma analyticOnNhd_sqrt_disk :
    AnalyticOnNhd ℝ (fun y : Fin 2 → ℝ ↦ (Real.sqrt (1 - y 0 ^ 2 - y 1 ^ 2) : ℂ))
      {y : Fin 2 → ℝ | y 0 ^ 2 + y 1 ^ 2 < 1} := by
  intro y0 hy0
  set p : (Fin 2 → ℝ) → ℝ := fun y ↦ 1 - y 0 ^ 2 - y 1 ^ 2
  have hp_pos : 0 < p y0 := by dsimp [p]; linarith [hy0]
  have hp_ana : AnalyticAt ℝ p y0 := by
    have h0 : AnalyticAt ℝ (fun y : Fin 2 → ℝ ↦ y 0) y0 :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).analyticAt y0
    have h1 : AnalyticAt ℝ (fun y : Fin 2 → ℝ ↦ y 1) y0 :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).analyticAt y0
    exact (analyticAt_const.sub (h0.pow 2)).sub (h1.pow 2)
  have hpC_ana : AnalyticAt ℝ (fun y : Fin 2 → ℝ ↦ (p y : ℂ)) y0 :=
    (Complex.ofRealCLM.analyticAt (p y0)).comp hp_ana
  have hlog_ana : AnalyticAt ℝ (fun y : Fin 2 → ℝ ↦ Complex.log (p y : ℂ)) y0 :=
    ((Complex.analyticAt_log (Or.inl hp_pos)).restrict_scalars ℝ).comp hpC_ana
  have hexp_ana : AnalyticAt ℝ (fun y : Fin 2 → ℝ ↦ Complex.exp ((1 / 2 : ℂ) * Complex.log (p y : ℂ))) y0 :=
    (analyticAt_const.mul hlog_ana).cexp
  have hopen : IsOpen {y : Fin 2 → ℝ | y 0 ^ 2 + y 1 ^ 2 < 1} :=
    isOpen_lt (((continuous_apply (0 : Fin 2)).pow 2).add ((continuous_apply (1 : Fin 2)).pow 2))
      continuous_const
  refine hexp_ana.congr ?_
  filter_upwards [hopen.mem_nhds hy0] with y hy
  have hpy : 0 < p y := by dsimp [p]; linarith [hy]
  rw [← Complex.ofReal_log hpy.le, ← Complex.ofReal_ofNat, ← Complex.ofReal_one,
    ← Complex.ofReal_div, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
  congr 1
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpy, mul_comm]

lemma spinHalfKernel_analytic_in_chart (n0 : Sphere2) (r c : Fin 2) :
    AnalyticOnNhd ℝ (fun y : Fin 2 → ℝ ↦ spinHalfKernel 1 ((sphereHemiChart n0).symm y) r c)
      (sphereHemiChart n0).target := by
  have hopen : IsOpen (sphereHemiChart n0).target := OpenPartialHomeomorph.open_target _
  have h0 : AnalyticOnNhd ℝ (fun y : Fin 2 → ℝ ↦ (y 0 : ℂ)) (sphereHemiChart n0).target :=
    fun y _ ↦ (Complex.ofRealCLM.analyticAt (y 0)).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).analyticAt y)
  have h1 : AnalyticOnNhd ℝ (fun y : Fin 2 → ℝ ↦ (y 1 : ℂ)) (sphereHemiChart n0).target :=
    fun y _ ↦ (Complex.ofRealCLM.analyticAt (y 1)).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).analyticAt y)
  have hsq : AnalyticOnNhd ℝ (fun y : Fin 2 → ℝ ↦ (Real.sqrt (1 - y 0 ^ 2 - y 1 ^ 2) : ℂ))
      (sphereHemiChart n0).target := analyticOnNhd_sqrt_disk
  have hcoord : ∀ j : Fin 3, AnalyticOnNhd ℝ
      (fun y : Fin 2 → ℝ ↦ (((sphereHemiChart n0).symm y).1 j : ℂ)) (sphereHemiChart n0).target := by
    intro j
    have heq : Set.EqOn
        (fun y : Fin 2 → ℝ ↦ (((sphereHemiChart n0).symm y).1 j : ℂ))
        (fun y : Fin 2 → ℝ ↦ (y 0 : ℂ) * (sphereTan1 n0 j : ℂ) +
          (y 1 : ℂ) * (sphereTan2 n0 j : ℂ) +
          (Real.sqrt (1 - y 0 ^ 2 - y 1 ^ 2) : ℂ) * (n0.1 j : ℂ))
        (sphereHemiChart n0).target := by
      intro y hy
      change ((if h : y 0 ^ 2 + y 1 ^ 2 < 1 then _ else n0).1 j : ℂ) = _
      rw [dif_pos hy]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_add,
        Complex.ofReal_mul]
    have hana : AnalyticOnNhd ℝ
        (fun y : Fin 2 → ℝ ↦ (y 0 : ℂ) * (sphereTan1 n0 j : ℂ) +
          (y 1 : ℂ) * (sphereTan2 n0 j : ℂ) +
          (Real.sqrt (1 - y 0 ^ 2 - y 1 ^ 2) : ℂ) * (n0.1 j : ℂ))
        (sphereHemiChart n0).target :=
      ((h0.mul analyticOnNhd_const).add (h1.mul analyticOnNhd_const)).add
        (hsq.mul analyticOnNhd_const)
    exact hana.congr_of_eventuallyEq (fun y hy ↦ Filter.eventually_of_mem (hopen.mem_nhds hy) heq)
  unfold spinHalfKernel spinDotJ
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact analyticOnNhd_const.add
    (analyticOnNhd_const.mul
      ((((hcoord 0).mul analyticOnNhd_const).add ((hcoord 1).mul analyticOnNhd_const)).add
        ((hcoord 2).mul analyticOnNhd_const)))

/-! ### 4. Concrete `GeneralSWKernel SU2 Sphere2 2 su2FundRep` -/

/-- Concrete `GeneralSWKernel` witnessing non-vacuity of Theorem 1.4(a)–(b)
on `G = SU(2)`, `M = S²`, `d = 2`, `π = su2FundRep`, `Δ = spinHalfKernel 1`. -/
noncomputable def su2SphereSWKernel : GeneralSWKernel SU2 Sphere2 2 su2FundRep where
  compactM := inferInstance
  t2M := inferInstance
  connectedM := inferInstance
  borelM := inferInstance
  contAction := continuous_su2_smul_sphere2
  mu := sphere2Mu
  mu_openPos := sphere2Mu_isOpenPosMeasure
  mu_finite := sphere2Mu_isFiniteMeasure
  mu_total := sphere2Mu_univ
  Δ := spinHalfKernel 1
  continuous_Δ r c := (proposition_2_2_sw_kernel_exists.2.1).continuous_entries r c
  hermitian := (proposition_2_2_sw_kernel_exists.2.1).hermitian
  trace_one := (proposition_2_2_sw_kernel_exists.2.1).trace_one
  resolution r c := by
    rw [integral_sphere2Mu_eq_sphereMuIntegralC
      ((proposition_2_2_sw_kernel_exists.2.1).continuous_entries r c)]
    exact (proposition_2_2_sw_kernel_exists.2.1).resolution r c
  covariant := spinHalfKernel_covariant_su2
  tracial A B := by
    have hcont : Continuous (fun n : Sphere2 ↦
        (A * spinHalfKernel 1 n).trace * (B * spinHalfKernel 1 n).trace) := by
      have hent := (proposition_2_2_sw_kernel_exists.2.1).continuous_entries
      have htr : ∀ M : SpinOp 1, Continuous (fun n : Sphere2 ↦ (M * spinHalfKernel 1 n).trace) := by
        intro M
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
        exact continuous_finset_sum _ fun i _ ↦ continuous_finset_sum _ fun k _ ↦
          continuous_const.mul (hent k i)
      exact (htr A).mul (htr B)
    rw [integral_sphere2Mu_eq_sphereMuIntegralC hcont]
    exact (proposition_2_2_sw_kernel_exists.2.1).tracial A B
  dimM := 2
  chart := sphereHemiChart
  mem_chart_source n0 := by
    change 0 < inner ℝ n0.1 n0.1
    rw [real_inner_self_eq_norm_sq, n0.2]
    norm_num
  chart_target_preconnected := sphereHemiChart_target_preconnected
  Δ_analytic_in_chart := spinHalfKernel_analytic_in_chart

end Hudson
