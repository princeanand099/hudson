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

/-! ### 0. Topology of `Sphere2`: Compact and Connected -/

lemma sphere2_eq_sphere : ({ n : Vec3 | ‖n‖ = 1 } : Set Vec3) = Metric.sphere (0 : Vec3) 1 := by
  ext n; simp [Metric.mem_sphere, dist_zero_right]

instance : CompactSpace Sphere2 := by
  have hc : IsCompact ({ n : Vec3 | ‖n‖ = 1 } : Set Vec3) := by
    rw [sphere2_eq_sphere]; exact isCompact_sphere 0 1
  exact isCompact_iff_compactSpace.mp hc

lemma continuous_spherePtS2_pair : Continuous (fun p : ℝ × ℝ ↦ spherePtS2 p.1 p.2) := by
  refine Continuous.subtype_mk ?_ _
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp ?_
  refine continuous_pi fun i ↦ ?_
  have hu' : Continuous (fun p : ℝ × ℝ ↦ max (-1 : ℝ) (min 1 p.1)) :=
    continuous_const.max (continuous_const.min continuous_fst)
  have hsq : Continuous (fun p : ℝ × ℝ ↦ Real.sqrt (1 - (max (-1 : ℝ) (min 1 p.1)) ^ 2)) :=
    Real.continuous_sqrt.comp (continuous_const.sub (hu'.pow 2))
  fin_cases i <;> simp only [spherePtVec, mkVec3, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · exact hsq.mul (Real.continuous_cos.comp continuous_snd)
  · exact hsq.mul (Real.continuous_sin.comp continuous_snd)
  · exact hu'

lemma spherePtS2_surjective_Icc (q : Sphere2) :
    ∃ u ∈ Set.Icc (-1 : ℝ) 1, ∃ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), spherePtS2 u φ = q := by
  have hq : q.1 0 ^ 2 + q.1 1 ^ 2 + q.1 2 ^ 2 = 1 := by
    have := norm_sq_vec3 q.1; rw [q.2, one_pow] at this; exact this.symm
  have hu_ge : -1 ≤ q.1 2 := by nlinarith
  have hu_le : q.1 2 ≤ 1 := by nlinarith
  have hclamp : max (-1 : ℝ) (min 1 (q.1 2)) = q.1 2 := by
    rw [min_eq_right hu_le, max_eq_right hu_ge]
  set r : ℝ := Real.sqrt (1 - q.1 2 ^ 2)
  have hr_sq : r ^ 2 = q.1 0 ^ 2 + q.1 1 ^ 2 := by
    rw [Real.sq_sqrt (by nlinarith)]; linarith
  by_cases hr0 : r = 0
  · have hx0 : q.1 0 = 0 := by nlinarith
    have hy0 : q.1 1 = 0 := by nlinarith
    refine ⟨q.1 2, ⟨hu_ge, hu_le⟩, 0, ⟨le_rfl, by positivity⟩, ?_⟩
    apply Subtype.ext; ext i
    fin_cases i <;> simp [spherePtS2, spherePtVec, mkVec3, hclamp, hx0, hy0] <;> exact hr0
  · have hr_pos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr0)
    set z : ℂ := ⟨q.1 0 / r, q.1 1 / r⟩
    have hz_norm : ‖z‖ = 1 := by
      have hsq : ‖z‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        dsimp [z]; field_simp [hr_pos.ne']; linarith
      nlinarith [norm_nonneg z]
    have hz_ne : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hz_norm; norm_num at hz_norm
    set θ : ℝ := Complex.arg z
    have hcosθ : Real.cos θ = q.1 0 / r := by
      have := Complex.cos_arg hz_ne; rw [hz_norm, div_one] at this; exact this
    have hsinθ : Real.sin θ = q.1 1 / r := by
      have := Complex.sin_arg z; rw [hz_norm, div_one] at this; exact this
    set φ : ℝ := if 0 ≤ θ then θ else θ + 2 * Real.pi
    have hφ_mem : φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
      have hlo := Complex.neg_pi_lt_arg z
      have hhi := Complex.arg_le_pi z
      dsimp [φ]; split_ifs with h0
      · exact ⟨h0, by linarith [Real.pi_pos]⟩
      · exact ⟨by linarith [Real.pi_pos], by linarith⟩
    have hcosφ : Real.cos φ = q.1 0 / r := by
      dsimp [φ]; split_ifs
      · exact hcosθ
      · rw [Real.cos_add_two_pi]; exact hcosθ
    have hsinφ : Real.sin φ = q.1 1 / r := by
      dsimp [φ]; split_ifs
      · exact hsinθ
      · rw [Real.sin_add_two_pi]; exact hsinθ
    refine ⟨q.1 2, ⟨hu_ge, hu_le⟩, φ, hφ_mem, ?_⟩
    apply Subtype.ext; ext i
    fin_cases i
    · simp only [spherePtS2, spherePtVec, mkVec3, hclamp, Matrix.cons_val_zero]
      change r * Real.cos φ = q.1 0
      rw [hcosφ, mul_div_cancel₀ _ hr_pos.ne']
    · simp only [spherePtS2, spherePtVec, mkVec3, hclamp, Matrix.cons_val_one, Matrix.head_cons]
      change r * Real.sin φ = q.1 1
      rw [hsinφ, mul_div_cancel₀ _ hr_pos.ne']
    · simp only [spherePtS2, spherePtVec, mkVec3, hclamp, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      rfl

instance : ConnectedSpace Sphere2 := by
  have hsurj : Function.Surjective (fun p : ℝ × ℝ ↦ spherePtS2 p.1 p.2) := by
    intro q
    rcases spherePtS2_surjective_Icc q with ⟨u, _, φ, _, h⟩
    exact ⟨(u, φ), h⟩
  have himg : IsConnected (Set.range (fun p : ℝ × ℝ ↦ spherePtS2 p.1 p.2)) :=
    isConnected_range continuous_spherePtS2_pair
  rw [hsurj.range_eq] at himg
  haveI : PreconnectedSpace Sphere2 := ⟨himg.isPreconnected⟩
  exact ⟨himg.nonempty.to_subtype⟩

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
    rw [su2AdMat_one, Matrix.one_mulVec]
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

/-- Product Lebesgue measure on `(-1, 1) × (0, 2π)`. -/
noncomputable def sphereBoxMu : Measure (ℝ × ℝ) :=
  (volume.restrict (Set.Ioo (-1 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi)))

instance sphereBoxMu_isFiniteMeasure : IsFiniteMeasure sphereBoxMu := by
  unfold sphereBoxMu
  haveI : IsFiniteMeasure (volume.restrict (Set.Ioo (-1 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  haveI : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  infer_instance

/-- Normalized `SU(2)`-invariant measure on `S²` of total mass `2 = 2j + 1` (`j = 1/2`). -/
noncomputable def sphere2Mu : Measure Sphere2 :=
  ENNReal.ofReal (2 / (4 * Real.pi)) • sphereBoxMu.map (fun p : ℝ × ℝ ↦ spherePtS2 p.1 p.2)

instance sphere2Mu_isFiniteMeasure : IsFiniteMeasure sphere2Mu := by
  unfold sphere2Mu
  haveI : IsFiniteMeasure (sphereBoxMu.map (fun p : ℝ × ℝ ↦ spherePtS2 p.1 p.2)) :=
    Measure.isFiniteMeasure_map _ _
  exact ⟨by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩

instance sphere2Mu_isOpenPosMeasure : Measure.IsOpenPosMeasure sphere2Mu := by
  constructor
  intro U hU hne
  rcases hne with ⟨q, hq⟩
  rcases spherePtS2_surjective_Icc q with ⟨u1, hu1, φ1, hφ1, hq_eq⟩
  have hpre_open : IsOpen ((fun p : ℝ × ℝ ↦ spherePtS2 p.1 p.2) ⁻¹' U) :=
    hU.preimage continuous_spherePtS2_pair
  have hmem1 : (u1, φ1) ∈ (fun p : ℝ × ℝ ↦ spherePtS2 p.1 p.2) ⁻¹' U := by
    change spherePtS2 u1 φ1 ∈ U; rw [hq_eq]; exact hq
  rcases Metric.isOpen_iff.mp hpre_open (u1, φ1) hmem1 with ⟨r, hr_pos, hball⟩
  -- Perturb `(u1, φ1) ∈ [-1, 1] × [0, 2π]` slightly into the open box `(-1, 1) × (0, 2π)`.
  let u0 : ℝ := if u1 ≤ 0 then u1 + min (r / 4) (1 / 2) else u1 - min (r / 4) (1 / 2)
  let φ0 : ℝ := if φ1 ≤ Real.pi then φ1 + min (r / 4) (Real.pi / 2) else φ1 - min (r / 4) (Real.pi / 2)
  have hu0_mem : u0 ∈ Set.Ioo (-1 : ℝ) 1 := by
    have h1 : 0 < min (r / 4) (1 / 2) := lt_min (by linarith) (by norm_num)
    have h2 : min (r / 4) (1 / 2) ≤ 1 / 2 := min_le_right _ _
    dsimp [u0]; split_ifs with h
    · exact ⟨by linarith [hu1.1], by linarith⟩
    · exact ⟨by linarith, by linarith [hu1.2]⟩
  have hφ0_mem : φ0 ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) := by
    have h1 : 0 < min (r / 4) (Real.pi / 2) := lt_min (by linarith) (by linarith [Real.pi_pos])
    have h2 : min (r / 4) (Real.pi / 2) ≤ Real.pi / 2 := min_le_right _ _
    dsimp [φ0]; split_ifs with h
    · exact ⟨by linarith [hφ1.1], by linarith [Real.pi_pos]⟩
    · exact ⟨by linarith [Real.pi_pos], by linarith [hφ1.2]⟩
  have hmem0 : (u0, φ0) ∈ (fun p : ℝ × ℝ ↦ spherePtS2 p.1 p.2) ⁻¹' U := by
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    have hdu : |u0 - u1| < r := by
      have h1 : min (r / 4) (1 / 2) ≤ r / 4 := min_le_left _ _
      have h2 : 0 < min (r / 4) (1 / 2) := lt_min (by linarith) (by norm_num)
      dsimp [u0]; split_ifs <;> rw [abs_lt] <;> constructor <;> linarith
    have hdφ : |φ0 - φ1| < r := by
      have h1 : min (r / 4) (Real.pi / 2) ≤ r / 4 := min_le_left _ _
      have h2 : 0 < min (r / 4) (Real.pi / 2) := lt_min (by linarith) (by linarith [Real.pi_pos])
      dsimp [φ0]; split_ifs <;> rw [abs_lt] <;> constructor <;> linarith
    exact max_lt hdu hdφ
  have hinter_open : IsOpen (((fun p : ℝ × ℝ ↦ spherePtS2 p.1 p.2) ⁻¹' U) ∩
      (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi))) :=
    hpre_open.inter (isOpen_Ioo.prod isOpen_Ioo)
  rcases Metric.isOpen_iff.mp hinter_open (u0, φ0) ⟨hmem0, hu0_mem, hφ0_mem⟩ with ⟨δ, hδ_pos, hbox⟩
  have hsub : (Set.Ioo (u0 - δ / 2) (u0 + δ / 2) ×ˢ Set.Ioo (φ0 - δ / 2) (φ0 + δ / 2)) ⊆
      ((fun p : ℝ × ℝ ↦ spherePtS2 p.1 p.2) ⁻¹' U) ∩
      (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi)) := by
    intro p hp
    apply hbox
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt (abs_lt.mpr ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩)
      (abs_lt.mpr ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩)
  have hbox_pos : 0 < sphereBoxMu (Set.Ioo (u0 - δ / 2) (u0 + δ / 2) ×ˢ Set.Ioo (φ0 - δ / 2) (φ0 + δ / 2)) := by
    rw [sphereBoxMu, Measure.prod_prod]
    have hsub1 : Set.Ioo (u0 - δ / 2) (u0 + δ / 2) ⊆ Set.Ioo (-1 : ℝ) 1 := fun u hu ↦
      (hsub (p := (u, φ0)) ⟨hu, ⟨by linarith, by linarith⟩⟩).2.1
    have hsub2 : Set.Ioo (φ0 - δ / 2) (φ0 + δ / 2) ⊆ Set.Ioo (0 : ℝ) (2 * Real.pi) := fun φ hφ ↦
      (hsub (p := (u0, φ)) ⟨⟨by linarith, by linarith⟩, hφ⟩).2.2
    rw [Measure.restrict_apply isOpen_Ioo.measurableSet, Set.inter_eq_left.mpr hsub1,
      Measure.restrict_apply isOpen_Ioo.measurableSet, Set.inter_eq_left.mpr hsub2,
      Real.volume_Ioo, Real.volume_Ioo]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by linarith)).ne'
      (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have hc_pos : (0 : ℝ) < 2 / (4 * Real.pi) := by positivity
  rw [sphere2Mu, Measure.smul_apply, smul_eq_mul,
    Measure.map_apply continuous_spherePtS2_pair.measurable hU.measurableSet]
  exact mul_ne_zero (ENNReal.ofReal_pos.mpr hc_pos).ne'
    (hbox_pos.trans_le (measure_mono (hsub.trans Set.inter_subset_left))).ne'

lemma integral_sphere2Mu_eq_sphereMuIntegral {F : Sphere2 → ℝ} (hF : Continuous F) :
    ∫ x, F x ∂sphere2Mu = sphereMuIntegral 1 F := by
  have hc_pos : (0 : ℝ) < 2 / (4 * Real.pi) := by positivity
  rw [sphere2Mu, integral_smul_measure, ENNReal.toReal_ofReal hc_pos.le, smul_eq_mul]
  rw [integral_map continuous_spherePtS2_pair.measurable.aemeasurable hF.aestronglyMeasurable]
  have hint : Integrable (fun p : ℝ × ℝ ↦ F (spherePtS2 p.1 p.2)) sphereBoxMu := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
    refine Integrable.of_bound (hF.comp continuous_spherePtS2_pair).aestronglyMeasurable C ?_
    exact Filter.Eventually.of_forall fun p ↦ hC (spherePtS2 p.1 p.2) (Set.mem_univ _)
  rw [sphereBoxMu, integral_prod _ hint]
  have hinner : ∀ u : ℝ, ∫ φ in Set.Ioo (0 : ℝ) (2 * Real.pi), F (spherePtS2 u φ) =
      ∫ φ in (0 : ℝ)..(2 * Real.pi), F (spherePtS2 u φ) := by
    intro u
    rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
  simp_rw [hinner]
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  unfold sphereMuIntegral sphereNormIntegral
  norm_num; ring

lemma integral_sphere2Mu_eq_sphereMuIntegralC {F : Sphere2 → ℂ} (hF : Continuous F) :
    ∫ x, F x ∂sphere2Mu = sphereMuIntegralC 1 F := by
  have hint : Integrable F sphere2Mu :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  apply Complex.ext
  · rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hint]
    change ∫ x, (Complex.re ∘ F) x ∂sphere2Mu = (sphereMuIntegralC 1 F).re
    rw [integral_sphere2Mu_eq_sphereMuIntegral (Complex.continuous_re.comp hF)]
    unfold sphereMuIntegral sphereNormIntegral sphereMuIntegralC
    have hre1 : ∀ u : ℝ, (∫ φ in (0 : ℝ)..(2 * Real.pi), F (spherePtS2 u φ)).re =
        ∫ φ in (0 : ℝ)..(2 * Real.pi), (F (spherePtS2 u φ)).re := fun u ↦ by
      rw [← Complex.reCLM_apply, ← ContinuousLinearMap.intervalIntegral_comp_comm]
      · rfl
      · exact (hF.comp (continuous_spherePtS2_pair.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
    have hre2 : (∫ u in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), F (spherePtS2 u φ)).re =
        ∫ u in (-1 : ℝ)..1, (∫ φ in (0 : ℝ)..(2 * Real.pi), F (spherePtS2 u φ)).re := by
      rw [← Complex.reCLM_apply, ← ContinuousLinearMap.intervalIntegral_comp_comm]
      · rfl
      · have hcont : Continuous (fun u : ℝ ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi), F (spherePtS2 u φ)) :=
          intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (f := fun u φ ↦ F (spherePtS2 u φ)) (hF.comp continuous_spherePtS2_pair) 0 (2 * Real.pi)
        exact hcont.intervalIntegrable _ _
    simp only [Complex.mul_re, Complex.div_ofNat_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.natCast_re, Complex.natCast_im, Complex.one_re, Complex.one_im, Complex.add_re,
      Complex.add_im, zero_mul, sub_zero, add_zero, one_div]
    rw [hre2]
    simp_rw [hre1]
    simp [Complex.inv_re, Complex.normSq_ofReal, div_eq_mul_inv]
  · rw [← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hint]
    change ∫ x, (Complex.im ∘ F) x ∂sphere2Mu = (sphereMuIntegralC 1 F).im
    rw [integral_sphere2Mu_eq_sphereMuIntegral (Complex.continuous_im.comp hF)]
    unfold sphereMuIntegral sphereNormIntegral sphereMuIntegralC
    have him1 : ∀ u : ℝ, (∫ φ in (0 : ℝ)..(2 * Real.pi), F (spherePtS2 u φ)).im =
        ∫ φ in (0 : ℝ)..(2 * Real.pi), (F (spherePtS2 u φ)).im := fun u ↦ by
      rw [← Complex.imCLM_apply, ← ContinuousLinearMap.intervalIntegral_comp_comm]
      · rfl
      · exact (hF.comp (continuous_spherePtS2_pair.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
    have him2 : (∫ u in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), F (spherePtS2 u φ)).im =
        ∫ u in (-1 : ℝ)..1, (∫ φ in (0 : ℝ)..(2 * Real.pi), F (spherePtS2 u φ)).im := by
      rw [← Complex.imCLM_apply, ← ContinuousLinearMap.intervalIntegral_comp_comm]
      · rfl
      · have hcont : Continuous (fun u : ℝ ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi), F (spherePtS2 u φ)) :=
          intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (f := fun u φ ↦ F (spherePtS2 u φ)) (hF.comp continuous_spherePtS2_pair) 0 (2 * Real.pi)
        exact hcont.intervalIntegrable _ _
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.natCast_re, Complex.natCast_im, Complex.one_re, Complex.one_im, Complex.add_re,
      Complex.add_im, zero_mul, sub_zero, add_zero, zero_add, one_div]
    rw [him2]
    simp_rw [him1]
    simp [Complex.inv_re, Complex.inv_im, Complex.normSq_ofReal, div_eq_mul_inv]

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
      ring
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
        he1_sq - (sphereTan1 n0 0 * n0.1 0 + sphereTan1 n0 1 * n0.1 1 + sphereTan1 n0 2 * n0.1 2) * he1_dot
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
  have he21 : inner ℝ (sphereTan2 n0) (sphereTan1 n0) = 0 := by rw [real_inner_comm]; exact he12
  have hn1 : inner ℝ n0.1 (sphereTan1 n0) = 0 := by rw [real_inner_comm]; exact he1n
  have hn2 : inner ℝ n0.1 (sphereTan2 n0) = 0 := by rw [real_inner_comm]; exact he2n
  let r : Vec3 := x - (inner ℝ x (sphereTan1 n0) • sphereTan1 n0 +
      inner ℝ x (sphereTan2 n0) • sphereTan2 n0 + inner ℝ x n0.1 • n0.1)
  have hr1 : inner ℝ r (sphereTan1 n0) = 0 := by
    dsimp [r]
    rw [inner_sub_left, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
      inner_smul_left, real_inner_self_eq_norm_sq, he1, he21, hn1]
    simp
  have hr2 : inner ℝ r (sphereTan2 n0) = 0 := by
    dsimp [r]
    rw [inner_sub_left, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
      inner_smul_left, he12, real_inner_self_eq_norm_sq, he2, hn2]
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
    have hr1_sq : (sphereTan1 n0 0 * r 0 + sphereTan1 n0 1 * r 1 + sphereTan1 n0 2 * r 2) ^ 2 = 0 := by
      rw [hr1]; ring
    have hr2_sq : ((n0.1 1 * sphereTan1 n0 2 - n0.1 2 * sphereTan1 n0 1) * r 0 +
        (n0.1 2 * sphereTan1 n0 0 - n0.1 0 * sphereTan1 n0 2) * r 1 +
        (n0.1 0 * sphereTan1 n0 1 - n0.1 1 * sphereTan1 n0 0) * r 2) ^ 2 = 0 := by
      rw [hr2]; ring
    have hr3_sq : (n0.1 0 * r 0 + n0.1 1 * r 1 + n0.1 2 * r 2) ^ 2 = 0 := by
      rw [hr3]; ring
    have hdet : (n0.1 0 ^ 2 + n0.1 1 ^ 2 + n0.1 2 ^ 2) *
        (sphereTan1 n0 0 ^ 2 + sphereTan1 n0 1 ^ 2 + sphereTan1 n0 2 ^ 2) -
        (sphereTan1 n0 0 * n0.1 0 + sphereTan1 n0 1 * n0.1 1 + sphereTan1 n0 2 * n0.1 2) ^ 2 = 1 := by
      rw [hn0, he1s, he1d]; ring
    rw [norm_sq_vec3]
    linear_combination
      -(r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2) * hdet +
      (sphereTan1 n0 0 ^ 2 + sphereTan1 n0 1 ^ 2 + sphereTan1 n0 2 ^ 2) * hr3_sq +
      (n0.1 0 ^ 2 + n0.1 1 ^ 2 + n0.1 2 ^ 2) * hr1_sq -
      2 * (sphereTan1 n0 0 * n0.1 0 + sphereTan1 n0 1 * n0.1 1 + sphereTan1 n0 2 * n0.1 2) *
        (n0.1 0 * r 0 + n0.1 1 * r 1 + n0.1 2 * r 2) * hr1 +
      hr2_sq
  have hr0 : r = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg r])
  exact sub_eq_zero.mp hr0

lemma norm_sq_onb_comb (n0 : Sphere2) (a b c : ℝ) :
    ‖a • sphereTan1 n0 + b • sphereTan2 n0 + c • n0.1‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  obtain ⟨he1, he2, he1n, he2n, he12⟩ := sphereTan_orthonormal n0
  have he21 : inner ℝ (sphereTan2 n0) (sphereTan1 n0) = 0 := by rw [real_inner_comm]; exact he12
  have hn1 : inner ℝ n0.1 (sphereTan1 n0) = 0 := by rw [real_inner_comm]; exact he1n
  have hn2 : inner ℝ n0.1 (sphereTan2 n0) = 0 := by rw [real_inner_comm]; exact he2n
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    real_inner_self_eq_norm_sq, he1, he2, n0.2, he1n, he2n, he12, he21, hn1, hn2,
    RCLike.conj_to_real]
  ring

/-- Inverse map of the open hemisphere chart centered at `n₀ ∈ S²`. -/
noncomputable def sphereHemiInv (n0 : Sphere2) (y : Fin 2 → ℝ) : Sphere2 :=
  if h : y 0 ^ 2 + y 1 ^ 2 < 1 then
    ⟨y 0 • sphereTan1 n0 + y 1 • sphereTan2 n0 + Real.sqrt (1 - y 0 ^ 2 - y 1 ^ 2) • n0.1, by
      have hsq : ‖y 0 • sphereTan1 n0 + y 1 • sphereTan2 n0 +
          Real.sqrt (1 - y 0 ^ 2 - y 1 ^ 2) • n0.1‖ ^ 2 = 1 := by
        rw [norm_sq_onb_comb, Real.sq_sqrt (by linarith)]; ring
      nlinarith [norm_nonneg (y 0 • sphereTan1 n0 + y 1 • sphereTan2 n0 +
        Real.sqrt (1 - y 0 ^ 2 - y 1 ^ 2) • n0.1)]⟩
  else n0

lemma sphereHemiInv_val {n0 : Sphere2} {y : Fin 2 → ℝ} (hy : y 0 ^ 2 + y 1 ^ 2 < 1) :
    (sphereHemiInv n0 y).1 =
      y 0 • sphereTan1 n0 + y 1 • sphereTan2 n0 + Real.sqrt (1 - y 0 ^ 2 - y 1 ^ 2) • n0.1 := by
  simp [sphereHemiInv, hy]

/-- Open hemisphere real-analytic chart centered at `n₀ ∈ S²`. -/
noncomputable def sphereHemiChart (n0 : Sphere2) : OpenPartialHomeomorph Sphere2 (Fin 2 → ℝ) where
  toFun n := ![inner ℝ n.1 (sphereTan1 n0), inner ℝ n.1 (sphereTan2 n0)]
  invFun := sphereHemiInv n0
  source := {n : Sphere2 | 0 < inner ℝ n.1 n0.1}
  target := {y : Fin 2 → ℝ | y 0 ^ 2 + y 1 ^ 2 < 1}
  map_source' n hn := by
    have hn' : 0 < inner ℝ n.1 n0.1 := hn
    have hnorm : inner ℝ n.1 (sphereTan1 n0) ^ 2 + inner ℝ n.1 (sphereTan2 n0) ^ 2 +
        inner ℝ n.1 n0.1 ^ 2 = 1 := by
      have hexp := vec3_expand_onb n0 n.1
      have hsq := congr_arg (fun v : Vec3 ↦ ‖v‖ ^ 2) hexp
      rw [n.2, one_pow, norm_sq_onb_comb] at hsq
      exact hsq.symm
    change inner ℝ n.1 (sphereTan1 n0) ^ 2 + inner ℝ n.1 (sphereTan2 n0) ^ 2 < 1
    have hpos : 0 < inner ℝ n.1 n0.1 ^ 2 := sq_pos_of_pos hn'
    linarith
  map_target' y hy := by
    have hy' : y 0 ^ 2 + y 1 ^ 2 < 1 := hy
    obtain ⟨_, _, he1n, he2n, _⟩ := sphereTan_orthonormal n0
    change 0 < inner ℝ (sphereHemiInv n0 y).1 n0.1
    rw [sphereHemiInv_val hy']
    rw [inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left,
      he1n, he2n, real_inner_self_eq_norm_sq, n0.2]
    simp only [RCLike.conj_to_real, mul_zero, add_zero, zero_add, one_pow, mul_one]
    exact Real.sqrt_pos.mpr (by linarith)
  left_inv' n hn := by
    have hn' : 0 < inner ℝ n.1 n0.1 := hn
    have hnorm : inner ℝ n.1 (sphereTan1 n0) ^ 2 + inner ℝ n.1 (sphereTan2 n0) ^ 2 +
        inner ℝ n.1 n0.1 ^ 2 = 1 := by
      have hexp := vec3_expand_onb n0 n.1
      have hsq := congr_arg (fun v : Vec3 ↦ ‖v‖ ^ 2) hexp
      rw [n.2, one_pow, norm_sq_onb_comb] at hsq
      exact hsq.symm
    have hlt : inner ℝ n.1 (sphereTan1 n0) ^ 2 + inner ℝ n.1 (sphereTan2 n0) ^ 2 < 1 := by
      have hpos : 0 < inner ℝ n.1 n0.1 ^ 2 := sq_pos_of_pos hn'
      linarith
    apply Subtype.ext
    change (sphereHemiInv n0 ![inner ℝ n.1 (sphereTan1 n0), inner ℝ n.1 (sphereTan2 n0)]).1 = n.1
    rw [sphereHemiInv_val (by simpa using hlt)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    have hsqrt : Real.sqrt (1 - inner ℝ n.1 (sphereTan1 n0) ^ 2 - inner ℝ n.1 (sphereTan2 n0) ^ 2) =
        inner ℝ n.1 n0.1 := by
      rw [show 1 - inner ℝ n.1 (sphereTan1 n0) ^ 2 - inner ℝ n.1 (sphereTan2 n0) ^ 2 =
        inner ℝ n.1 n0.1 ^ 2 by linarith, Real.sqrt_sq (le_of_lt hn')]
    rw [hsqrt]
    exact (vec3_expand_onb n0 n.1).symm
  right_inv' y hy := by
    have hy' : y 0 ^ 2 + y 1 ^ 2 < 1 := hy
    obtain ⟨he1, he2, he1n, he2n, he12⟩ := sphereTan_orthonormal n0
    have he21 : inner ℝ (sphereTan2 n0) (sphereTan1 n0) = 0 := by rw [real_inner_comm]; exact he12
    have hn1 : inner ℝ n0.1 (sphereTan1 n0) = 0 := by rw [real_inner_comm]; exact he1n
    have hn2 : inner ℝ n0.1 (sphereTan2 n0) = 0 := by rw [real_inner_comm]; exact he2n
    ext i
    change (![inner ℝ (sphereHemiInv n0 y).1 (sphereTan1 n0),
      inner ℝ (sphereHemiInv n0 y).1 (sphereTan2 n0)]) i = y i
    rw [sphereHemiInv_val hy']
    fin_cases i
    · simp only [Matrix.cons_val_zero, inner_add_left, inner_smul_left,
        real_inner_self_eq_norm_sq, he1, he21, hn1, RCLike.conj_to_real]
      simp
    · simp only [Matrix.cons_val_one, Matrix.head_cons, inner_add_left, inner_smul_left,
        he12, real_inner_self_eq_norm_sq, he2, hn2, RCLike.conj_to_real]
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
    exact hcont.restrict.congr fun y ↦ (sphereHemiInv_val y.2).symm

lemma sphereHemiChart_target_preconnected (n0 : Sphere2) :
    IsPreconnected (sphereHemiChart n0).target := by
  have hconv : Convex ℝ {y : Fin 2 → ℝ | y 0 ^ 2 + y 1 ^ 2 < 1} := by
    intro x hx y hy a b ha hb hab
    have hx' : x 0 ^ 2 + x 1 ^ 2 < 1 := hx
    have hy' : y 0 ^ 2 + y 1 ^ 2 < 1 := hy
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
        rw [ha0, hb1]; linarith
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        nlinarith
    linarith
  exact hconv.isPreconnected

lemma analyticOnNhd_sqrt_disk :
    AnalyticOnNhd ℝ (fun y : Fin 2 → ℝ ↦ (Real.sqrt (1 - y 0 ^ 2 - y 1 ^ 2) : ℂ))
      {y : Fin 2 → ℝ | y 0 ^ 2 + y 1 ^ 2 < 1} := by
  intro y0 hy0
  have hy0' : y0 0 ^ 2 + y0 1 ^ 2 < 1 := hy0
  set p : (Fin 2 → ℝ) → ℝ := fun y ↦ 1 - y 0 ^ 2 - y 1 ^ 2
  have hp_pos : 0 < p y0 := by dsimp [p]; linarith
  have hp_ana : AnalyticAt ℝ p y0 := by
    have h0 : AnalyticAt ℝ (fun y : Fin 2 → ℝ ↦ y 0) y0 :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).analyticAt y0
    have h1 : AnalyticAt ℝ (fun y : Fin 2 → ℝ ↦ y 1) y0 :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).analyticAt y0
    exact (analyticAt_const.sub (h0.pow 2)).sub (h1.pow 2)
  have hlog_ana : AnalyticAt ℝ (fun y : Fin 2 → ℝ ↦ Real.log (p y)) y0 :=
    (analyticAt_id.log hp_pos).comp hp_ana
  have hexp_ana : AnalyticAt ℝ (fun y : Fin 2 → ℝ ↦ Real.exp ((1 / 2 : ℝ) * Real.log (p y))) y0 :=
    (analyticAt_const.mul hlog_ana).rexp
  have hsqrt_ana : AnalyticAt ℝ (fun y : Fin 2 → ℝ ↦ Real.sqrt (p y)) y0 := by
    have hopen : IsOpen {y : Fin 2 → ℝ | y 0 ^ 2 + y 1 ^ 2 < 1} :=
      isOpen_lt (((continuous_apply (0 : Fin 2)).pow 2).add ((continuous_apply (1 : Fin 2)).pow 2))
        continuous_const
    refine hexp_ana.congr ?_
    filter_upwards [hopen.mem_nhds hy0] with y hy
    have hy' : y 0 ^ 2 + y 1 ^ 2 < 1 := hy
    have hpy : 0 < p y := by dsimp [p]; linarith
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpy, mul_comm]
  exact (Complex.ofRealCLM.analyticAt (Real.sqrt (p y0))).comp hsqrt_ana

lemma spinHalfKernel_analytic_in_chart (n0 : Sphere2) (r c : Fin 2) :
    AnalyticOnNhd ℝ (fun y : Fin 2 → ℝ ↦ spinHalfKernel 1 ((sphereHemiChart n0).symm y) r c)
      (sphereHemiChart n0).target := by
  have hopen : IsOpen (sphereHemiChart n0).target := OpenPartialHomeomorph.open_target _
  have h0 : AnalyticOnNhd ℝ (fun y : Fin 2 → ℝ ↦ (y 0 : ℂ)) (sphereHemiChart n0).target := by
    intro y _
    have hproj : AnalyticAt ℝ (fun z : Fin 2 → ℝ ↦ z 0) y :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).analyticAt y
    exact AnalyticAt.comp (g := fun z : Fin 2 → ℝ ↦ z 0) (Complex.ofRealCLM.analyticAt (y 0)) hproj
  have h1 : AnalyticOnNhd ℝ (fun y : Fin 2 → ℝ ↦ (y 1 : ℂ)) (sphereHemiChart n0).target := by
    intro y _
    have hproj : AnalyticAt ℝ (fun z : Fin 2 → ℝ ↦ z 1) y :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).analyticAt y
    exact AnalyticAt.comp (g := fun z : Fin 2 → ℝ ↦ z 1) (Complex.ofRealCLM.analyticAt (y 1)) hproj
  have hsq : AnalyticOnNhd ℝ (fun y : Fin 2 → ℝ ↦ (Real.sqrt (1 - y 0 ^ 2 - y 1 ^ 2) : ℂ))
      (sphereHemiChart n0).target := analyticOnNhd_sqrt_disk
  have hcoord : ∀ j : Fin 3, AnalyticOnNhd ℝ
      (fun y : Fin 2 → ℝ ↦ (((sphereHemiChart n0).symm y).1 j : ℂ)) (sphereHemiChart n0).target := by
    intro j
    have heq : Set.EqOn
        (fun y : Fin 2 → ℝ ↦ (y 0 : ℂ) * (sphereTan1 n0 j : ℂ) +
          (y 1 : ℂ) * (sphereTan2 n0 j : ℂ) +
          (Real.sqrt (1 - y 0 ^ 2 - y 1 ^ 2) : ℂ) * (n0.1 j : ℂ))
        (fun y : Fin 2 → ℝ ↦ (((sphereHemiChart n0).symm y).1 j : ℂ))
        (sphereHemiChart n0).target := by
      intro y hy
      have hy' : y 0 ^ 2 + y 1 ^ 2 < 1 := hy
      change _ = ((sphereHemiInv n0 y).1 j : ℂ)
      rw [sphereHemiInv_val hy']
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_add,
        Complex.ofReal_mul]
    have hana : AnalyticOnNhd ℝ
        (fun y : Fin 2 → ℝ ↦ (y 0 : ℂ) * (sphereTan1 n0 j : ℂ) +
          (y 1 : ℂ) * (sphereTan2 n0 j : ℂ) +
          (Real.sqrt (1 - y 0 ^ 2 - y 1 ^ 2) : ℂ) * (n0.1 j : ℂ))
        (sphereHemiChart n0).target :=
      ((h0.mul analyticOnNhd_const).add (h1.mul analyticOnNhd_const)).add
        (hsq.mul analyticOnNhd_const)
    intro y hy
    exact (hana y hy).congr (Filter.eventually_of_mem (hopen.mem_nhds hy) heq)
  unfold spinHalfKernel spinDotJ
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact analyticOnNhd_const.add
    (analyticOnNhd_const.mul
      ((((hcoord 0).mul analyticOnNhd_const).add ((hcoord 1).mul analyticOnNhd_const)).add
        ((hcoord 2).mul analyticOnNhd_const)))

lemma continuous_spinHalfKernel_entry (r c : Fin 2) :
    Continuous (fun n : Sphere2 ↦ spinHalfKernel 1 n r c) := by
  have hc : ∀ j : Fin 3, Continuous (fun n : Sphere2 ↦ (n.1 j : ℂ)) := fun j ↦
    Complex.continuous_ofReal.comp ((EuclideanSpace.proj j).continuous.comp continuous_subtype_val)
  unfold spinHalfKernel spinDotJ
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact continuous_const.add
    (continuous_const.mul
      ((((hc 0).mul continuous_const).add ((hc 1).mul continuous_const)).add
        ((hc 2).mul continuous_const)))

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
  continuous_Δ := continuous_spinHalfKernel_entry
  hermitian := (proposition_2_2_sw_kernel_exists.2.1).hermitian
  trace_one := (proposition_2_2_sw_kernel_exists.2.1).trace_one
  resolution r c := by
    rw [integral_sphere2Mu_eq_sphereMuIntegralC (continuous_spinHalfKernel_entry r c)]
    exact (proposition_2_2_sw_kernel_exists.2.1).resolution r c
  covariant := spinHalfKernel_covariant_su2
  tracial A B := by
    have hcont : Continuous (fun n : Sphere2 ↦
        (A * spinHalfKernel 1 n).trace * (B * spinHalfKernel 1 n).trace) := by
      have htr : ∀ M : SpinOp 1, Continuous (fun n : Sphere2 ↦ (M * spinHalfKernel 1 n).trace) := by
        intro M
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
        exact continuous_finset_sum _ fun i _ ↦ continuous_finset_sum _ fun k _ ↦
          continuous_const.mul (continuous_spinHalfKernel_entry k i)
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
