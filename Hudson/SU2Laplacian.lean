/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import ChallengeDefs
import Hudson.Basic
import Hudson.SU2Group

/-!
# Concrete `ClosedRiemannianLaplacian SU2` and `SemisimpleCoverData SU2 SU2 2 su2FundRep`

Constructs non-vacuity witnesses for the abstract Riemannian manifold Laplacian
(`ClosedRiemannianLaplacian`) and semisimple Lie-group cover (`SemisimpleCoverData`)
on the concrete compact simply connected Lie group `SU(2) ≅ S³`, using:
- Right-invariant volume measure `su2Vol` pushed forward from the 4D unit ball;
- 0-homogeneous radial extensions to `ℝ⁴ \ {0}` for `C²` smoothness;
- Global orthonormal left-invariant vector fields `L_k f h = d/dt|_{t=0} f(h · exp(t X_k))`;
- Green's divergence theorem proved by differentiating the right-invariance of `su2Vol`
  under `hasDerivAt_integral_of_dominated_loc_of_deriv_le`.
-/

open scoped Matrix BigOperators
open MeasureTheory

namespace Hudson

/-! ### 1. Right-invariant finite open-positive volume measure on `SU2` -/

/-- Projection from `ℝ⁴` to `SU2 ≅ S³` (sending `0` to `1`). -/
noncomputable def projSU2 (x : Vec4) : SU2 :=
  if h : x = 0 then 1 else normalizeVec4 x h

lemma projSU2_of_ne_zero {x : Vec4} (hx : x ≠ 0) : projSU2 x = normalizeVec4 x hx :=
  dif_neg hx

lemma projSU2_val_of_ne_zero {x : Vec4} (hx : x ≠ 0) : (projSU2 x).1 = ‖x‖⁻¹ • x := by
  simp [projSU2, hx, normalizeVec4]

lemma projSU2_coe (h : SU2) : projSU2 h.1 = h := by
  have hne : h.1 ≠ 0 := by intro h0; have := h.2; rw [h0, norm_zero] at this; norm_num at this
  ext i
  simp [projSU2, hne, normalizeVec4, h.2]

lemma continuousOn_projSU2 : ContinuousOn projSU2 {x : Vec4 | x ≠ 0} := by
  have hcont : ContinuousOn (fun x : Vec4 ↦ ‖x‖⁻¹ • x) {x : Vec4 | x ≠ 0} :=
    (continuous_norm.continuousOn.inv₀ fun x hx ↦ norm_ne_zero_iff.mpr hx).smul continuousOn_id
  rw [continuousOn_iff_continuous_restrict]
  refine Continuous.subtype_mk ?_ _
  exact hcont.restrict.congr fun x ↦ (projSU2_val_of_ne_zero x.2).symm

lemma measurable_projSU2 : Measurable projSU2 := by
  have hopen : IsOpen ({x : Vec4 | x ≠ 0} : Set Vec4) := isOpen_ne
  have hmeas_on : MeasurableSet ({x : Vec4 | x ≠ 0} : Set Vec4) := hopen.measurableSet
  refine measurable_of_isOpen fun U hU ↦ ?_
  have hsplit : projSU2 ⁻¹' U =
      (projSU2 ⁻¹' U ∩ {x : Vec4 | x ≠ 0}) ∪ (projSU2 ⁻¹' U ∩ {0}) := by
    ext x
    by_cases hx : x = 0 <;> simp [hx]
  rw [hsplit]
  refine MeasurableSet.union ?_ ?_
  · have hopen_inter : IsOpen (projSU2 ⁻¹' U ∩ {x : Vec4 | x ≠ 0}) := by
      have := continuousOn_projSU2.isOpen_inter_preimage hopen hU
      simpa [Set.inter_comm] using this
    exact hopen_inter.measurableSet
  · by_cases h1 : (1 : SU2) ∈ U
    · have : projSU2 ⁻¹' U ∩ {0} = {0} := by
        ext x; simp [projSU2, h1]
      rw [this]; exact measurableSet_singleton 0
    · have : projSU2 ⁻¹' U ∩ {0} = ∅ := by
        ext x; simp [projSU2, h1]
      rw [this]; exact MeasurableSet.empty

/-- Finite right-invariant open-positive volume measure on `SU2`, pushed forward from the
4D unit ball. -/
noncomputable def su2Vol : Measure SU2 :=
  (volume.restrict (Metric.ball (0 : Vec4) 1)).map projSU2

instance su2Vol_isFiniteMeasure : IsFiniteMeasure su2Vol := by
  unfold su2Vol
  have hfin : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Vec4) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact ProperSpace.isCompact_closedBall (0 : Vec4) 1 |>.measure_lt_top |>.trans_le' (measure_mono Metric.ball_subset_closedBall)⟩
  exact Measure.isFiniteMeasure_map _ projSU2

instance su2Vol_isOpenPosMeasure : Measure.IsOpenPosMeasure su2Vol := by
  constructor
  intro U hU hne
  rcases hne with ⟨q, hq⟩
  rcases Metric.isOpen_iff.mp hU q hq with ⟨ε, hε, hball⟩
  set δ : ℝ := min (1 / 4) (ε / 8)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ_le1 : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_le2 : δ ≤ ε / 8 := min_le_right _ _
  set c : Vec4 := (1 / 2 : ℝ) • q.1
  have hc_norm : ‖c‖ = 1 / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), q.2, mul_one]
  have hsub : Metric.ball c δ ⊆ Metric.ball (0 : Vec4) 1 ∩ projSU2 ⁻¹' U := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hx_lt : ‖x‖ < 1 := by
      have h1 : ‖x‖ ≤ ‖x - c‖ + ‖c‖ := norm_le_norm_sub_add x c
      linarith
    have hx_gt : 1 / 4 < ‖x‖ := by
      have h1 : ‖c‖ - ‖x - c‖ ≤ ‖x‖ := by
        have := norm_sub_norm_le c x
        rw [norm_sub_rev] at this
        linarith
      linarith
    have hx_ne : x ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hx_gt; linarith
    refine ⟨by rw [Metric.mem_ball, dist_zero_right]; exact hx_lt, ?_⟩
    apply hball
    rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm, projSU2_val_of_ne_zero hx_ne]
    have hstep : ‖‖x‖⁻¹ • x - q.1‖ = ‖x‖⁻¹ * ‖x - ‖x‖ • q.1‖ := by
      have hpos : (0 : ℝ) < ‖x‖ := by linarith
      have heq : ‖x‖⁻¹ • (x - ‖x‖ • q.1) = ‖x‖⁻¹ • x - q.1 := by
        rw [smul_sub, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
      rw [← heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    rw [hstep]
    have htri : ‖x - ‖x‖ • q.1‖ ≤ ‖x - c‖ + ‖c - ‖x‖ • q.1‖ := norm_sub_le_norm_sub_add_norm_sub x c _
    have hdiff : ‖c - ‖x‖ • q.1‖ = |1 / 2 - ‖x‖| := by
      change ‖(1 / 2 : ℝ) • q.1 - ‖x‖ • q.1‖ = _
      rw [← sub_smul, norm_smul, q.2, mul_one, Real.norm_eq_abs]
    have habs : |1 / 2 - ‖x‖| ≤ ‖x - c‖ := by
      rw [← hc_norm, abs_sub_comm]
      exact abs_norm_sub_norm_le x c
    have hmul : ‖x‖⁻¹ * ‖x - ‖x‖ • q.1‖ < ε := by
      have h1 : ‖x - ‖x‖ • q.1‖ ≤ 2 * ‖x - c‖ := by linarith
      have h2 : ‖x‖⁻¹ < 4 := by
        rw [inv_lt_comm₀ (by linarith) (by norm_num)]
        linarith
      have h3 : (0 : ℝ) < ‖x‖⁻¹ := inv_pos.mpr (by linarith)
      nlinarith [norm_nonneg (x - ‖x‖ • q.1)]
    exact hmul
  have hpos : 0 < volume (Metric.ball c δ) := Metric.measure_ball_pos volume c hδ_pos
  rw [su2Vol, Measure.map_apply measurable_projSU2 hU.measurableSet,
    Measure.restrict_apply (measurable_projSU2 hU.measurableSet), Set.inter_comm]
  exact (hpos.trans_le (measure_mono hsub)).ne'

/-- Right multiplication on `ℝ⁴` by a unit quaternion `g : SU2` is a linear isometry equiv. -/
noncomputable def rmulLinearIsometryEquiv (g : SU2) : Vec4 ≃ₗᵢ[ℝ] Vec4 where
  toFun x := qmulVec x g.1
  map_add' x y := by
    ext i; fin_cases i <;> simp [qmulVec, mkVec4] <;> ring
  map_smul' c x := by
    ext i; fin_cases i <;> simp [qmulVec, mkVec4] <;> ring
  invFun x := qmulVec x (qconjVec g.1)
  left_inv x := by
    have hg : g.1 0 ^ 2 + g.1 1 ^ 2 + g.1 2 ^ 2 + g.1 3 ^ 2 = 1 := by
      have := norm_sq_vec4 g.1; rw [g.2] at this; linarith
    ext i; fin_cases i <;> simp [qmulVec, qconjVec, mkVec4]
    · linear_combination x 0 * hg
    · linear_combination x 1 * hg
    · linear_combination x 2 * hg
    · linear_combination x 3 * hg
  right_inv x := by
    have hg : g.1 0 ^ 2 + g.1 1 ^ 2 + g.1 2 ^ 2 + g.1 3 ^ 2 = 1 := by
      have := norm_sq_vec4 g.1; rw [g.2] at this; linarith
    ext i; fin_cases i <;> simp [qmulVec, qconjVec, mkVec4]
    · linear_combination x 0 * hg
    · linear_combination x 1 * hg
    · linear_combination x 2 * hg
    · linear_combination x 3 * hg
  norm_map' x := by
    change ‖qmulVec x g.1‖ = ‖x‖
    rw [norm_qmulVec, g.2, mul_one]

/-- Right multiplication by any `g : SU2` preserves `su2Vol`. -/
lemma measurePreserving_mul_right_su2Vol (g : SU2) :
    MeasurePreserving (fun h : SU2 ↦ h * g) su2Vol su2Vol := by
  have hcont : Continuous (fun h : SU2 ↦ h * g) := by
    refine Continuous.subtype_mk ?_ _
    change Continuous (fun h : SU2 ↦ rmulLinearIsometryEquiv g h.1)
    exact (rmulLinearIsometryEquiv g).continuous.comp continuous_subtype_val
  refine ⟨hcont.measurable, ?_⟩
  rw [su2Vol, Measure.map_map hcont.measurable measurable_projSU2]
  have hmp : MeasurePreserving (rmulLinearIsometryEquiv g) volume volume :=
    (rmulLinearIsometryEquiv g).measurePreserving
  have hmp_ball : MeasurePreserving (rmulLinearIsometryEquiv g)
      (volume.restrict (Metric.ball (0 : Vec4) 1))
      (volume.restrict (Metric.ball (0 : Vec4) 1)) := by
    have hmeas : Measurable (rmulLinearIsometryEquiv g) := (rmulLinearIsometryEquiv g).continuous.measurable
    refine ⟨hmeas, ?_⟩
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply hmeas hs, Measure.restrict_apply (hmeas hs), Measure.restrict_apply hs]
    rw [← hmp.measure_preimage (hs.inter Metric.isOpen_ball.measurableSet).nullMeasurableSet]
    congr 1
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Metric.mem_ball, dist_zero_right,
      (rmulLinearIsometryEquiv g).norm_map]
  have hae : (fun x : Vec4 ↦ projSU2 x * g) =ᵐ[volume.restrict (Metric.ball (0 : Vec4) 1)]
      (fun x : Vec4 ↦ projSU2 (rmulLinearIsometryEquiv g x)) := by
    have hzero : volume.restrict (Metric.ball (0 : Vec4) 1) ({0} : Set Vec4) = 0 := by
      rw [Measure.restrict_apply (measurableSet_singleton 0)]
      exact measure_mono_null Set.inter_subset_left (measure_singleton 0)
    have hne_ae : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : Vec4) 1)), x ≠ 0 := by
      rw [ae_iff]
      simpa only [not_not, Set.setOf_eq_eq_singleton] using hzero
    filter_upwards [hne_ae] with x hx
    have hgx : rmulLinearIsometryEquiv g x ≠ 0 := by
      intro h0
      exact hx ((rmulLinearIsometryEquiv g).map_eq_zero_iff.mp h0)
    ext i
    simp only [projSU2, hx, hgx, dite_false, normalizeVec4]
    change (qmulVec (‖x‖⁻¹ • x) g.1) i = (‖qmulVec x g.1‖⁻¹ • qmulVec x g.1) i
    rw [norm_qmulVec, g.2, mul_one]
    have hlin : qmulVec (‖x‖⁻¹ • x) g.1 = ‖x‖⁻¹ • qmulVec x g.1 :=
      (rmulLinearIsometryEquiv g).map_smul ‖x‖⁻¹ x
    rw [hlin]
  change Measure.map (fun x : Vec4 ↦ projSU2 x * g) (volume.restrict (Metric.ball (0 : Vec4) 1)) = _
  rw [Measure.map_congr hae]
  change Measure.map (projSU2 ∘ rmulLinearIsometryEquiv g) (volume.restrict (Metric.ball (0 : Vec4) 1)) = _
  rw [← Measure.map_map measurable_projSU2 (rmulLinearIsometryEquiv g).continuous.measurable,
    hmp_ball.map_eq]

/-- Right multiplication by `g : SU2` as a measurable equivalence `SU2 ≃ᵐ SU2`. -/
noncomputable def rmulMeasEquiv (g : SU2) : SU2 ≃ᵐ SU2 :=
  Homeomorph.toMeasurableEquiv
    { toFun := fun h ↦ h * g
      invFun := fun h ↦ h * g⁻¹
      left_inv := fun h ↦ by simp
      right_inv := fun h ↦ by simp
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        change Continuous (fun h : SU2 ↦ rmulLinearIsometryEquiv g h.1)
        exact (rmulLinearIsometryEquiv g).continuous.comp continuous_subtype_val
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        change Continuous (fun h : SU2 ↦ rmulLinearIsometryEquiv g⁻¹ h.1)
        exact (rmulLinearIsometryEquiv g⁻¹).continuous.comp continuous_subtype_val }

lemma integral_mul_right_su2Vol {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : SU2) (F : SU2 → E) :
    ∫ h, F (h * g) ∂su2Vol = ∫ h, F h ∂su2Vol :=
  (measurePreserving_mul_right_su2Vol g).integral_comp (rmulMeasEquiv g).measurableEmbedding F

instance : ContinuousMul SU2 where
  continuous_mul := by
    refine Continuous.subtype_mk ?_ _
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 4 ↦ ℝ)).comp ?_
    refine continuous_pi fun i ↦ ?_
    have h0 : Continuous (fun pq : SU2 × SU2 ↦ pq.1.1 0) :=
      (EuclideanSpace.proj (0 : Fin 4)).continuous.comp (continuous_subtype_val.comp continuous_fst)
    have h1 : Continuous (fun pq : SU2 × SU2 ↦ pq.1.1 1) :=
      (EuclideanSpace.proj (1 : Fin 4)).continuous.comp (continuous_subtype_val.comp continuous_fst)
    have h2 : Continuous (fun pq : SU2 × SU2 ↦ pq.1.1 2) :=
      (EuclideanSpace.proj (2 : Fin 4)).continuous.comp (continuous_subtype_val.comp continuous_fst)
    have h3 : Continuous (fun pq : SU2 × SU2 ↦ pq.1.1 3) :=
      (EuclideanSpace.proj (3 : Fin 4)).continuous.comp (continuous_subtype_val.comp continuous_fst)
    have k0 : Continuous (fun pq : SU2 × SU2 ↦ pq.2.1 0) :=
      (EuclideanSpace.proj (0 : Fin 4)).continuous.comp (continuous_subtype_val.comp continuous_snd)
    have k1 : Continuous (fun pq : SU2 × SU2 ↦ pq.2.1 1) :=
      (EuclideanSpace.proj (1 : Fin 4)).continuous.comp (continuous_subtype_val.comp continuous_snd)
    have k2 : Continuous (fun pq : SU2 × SU2 ↦ pq.2.1 2) :=
      (EuclideanSpace.proj (2 : Fin 4)).continuous.comp (continuous_subtype_val.comp continuous_snd)
    have k3 : Continuous (fun pq : SU2 × SU2 ↦ pq.2.1 3) :=
      (EuclideanSpace.proj (3 : Fin 4)).continuous.comp (continuous_subtype_val.comp continuous_snd)
    fin_cases i <;> simp only [qmulVec, mkVec4, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · exact (((h0.mul k0).sub (h1.mul k1)).sub (h2.mul k2)).sub (h3.mul k3)
    · exact (((h0.mul k1).add (h1.mul k0)).add (h2.mul k3)).sub (h3.mul k2)
    · exact (((h0.mul k2).sub (h1.mul k3)).add (h2.mul k0)).add (h3.mul k1)
    · exact (((h0.mul k3).add (h1.mul k2)).sub (h2.mul k1)).add (h3.mul k0)

/-! ### 2. Radial 0-homogeneous extensions and `C²` smoothness on `SU2` -/

/-- 0-homogeneous radial extension of a real-valued function on `SU2` to `ℝ⁴`. -/
noncomputable def su2ExtR (f : SU2 → ℝ) (x : Vec4) : ℝ :=
  if h : x = 0 then 0 else f (normalizeVec4 x h)

/-- 0-homogeneous radial extension of a complex-valued function on `SU2` to `ℝ⁴`. -/
noncomputable def su2ExtC (f : SU2 → ℂ) (x : Vec4) : ℂ :=
  if h : x = 0 then 0 else f (normalizeVec4 x h)

lemma su2ExtR_of_ne_zero (f : SU2 → ℝ) {x : Vec4} (hx : x ≠ 0) :
    su2ExtR f x = f (normalizeVec4 x hx) := dif_neg hx

lemma su2ExtC_of_ne_zero (f : SU2 → ℂ) {x : Vec4} (hx : x ≠ 0) :
    su2ExtC f x = f (normalizeVec4 x hx) := dif_neg hx

lemma su2ExtR_coe (f : SU2 → ℝ) (h : SU2) : su2ExtR f h.1 = f h := by
  have hne : h.1 ≠ 0 := by intro h0; have := h.2; rw [h0, norm_zero] at this; norm_num at this
  rw [su2ExtR_of_ne_zero f hne]
  congr 1; ext i; simp [normalizeVec4, h.2]

lemma su2ExtC_coe (f : SU2 → ℂ) (h : SU2) : su2ExtC f h.1 = f h := by
  have hne : h.1 ≠ 0 := by intro h0; have := h.2; rw [h0, norm_zero] at this; norm_num at this
  rw [su2ExtC_of_ne_zero f hne]
  congr 1; ext i; simp [normalizeVec4, h.2]

lemma su2ExtR_smul_pos (f : SU2 → ℝ) {x : Vec4} (hx : x ≠ 0) {r : ℝ} (hr : 0 < r) :
    su2ExtR f (r • x) = su2ExtR f x := by
  have hrx : r • x ≠ 0 := smul_ne_zero hr.ne' hx
  rw [su2ExtR_of_ne_zero f hrx, su2ExtR_of_ne_zero f hx]
  congr 1; ext i
  simp only [normalizeVec4, PiLp.smul_apply, smul_eq_mul, norm_smul, Real.norm_of_nonneg hr.le]
  field_simp [hr.ne']

lemma su2ExtC_smul_pos (f : SU2 → ℂ) {x : Vec4} (hx : x ≠ 0) {r : ℝ} (hr : 0 < r) :
    su2ExtC f (r • x) = su2ExtC f x := by
  have hrx : r • x ≠ 0 := smul_ne_zero hr.ne' hx
  rw [su2ExtC_of_ne_zero f hrx, su2ExtC_of_ne_zero f hx]
  congr 1; ext i
  simp only [normalizeVec4, PiLp.smul_apply, smul_eq_mul, norm_smul, Real.norm_of_nonneg hr.le]
  field_simp [hr.ne']

/-- Smoothness (`C²`) on `SU2` via 0-homogeneous radial extension on `ℝ⁴ \ {0}`. -/
def su2IsSmoothR (f : SU2 → ℝ) : Prop :=
  ContDiffOn ℝ 2 (su2ExtR f) {x : Vec4 | x ≠ 0}

def su2IsSmoothC (f : SU2 → ℂ) : Prop :=
  ContDiffOn ℝ 2 (su2ExtC f) {x : Vec4 | x ≠ 0}

lemma su2IsSmoothR_continuous {f : SU2 → ℝ} (hf : su2IsSmoothR f) : Continuous f := by
  have h : f = fun q : SU2 ↦ su2ExtR f q.1 := by ext q; exact (su2ExtR_coe f q).symm
  rw [h]
  exact hf.continuousOn.comp_continuous continuous_subtype_val fun q ↦ by
    intro h0; have := q.2; rw [h0, norm_zero] at this; norm_num at this

lemma su2IsSmoothC_continuous {f : SU2 → ℂ} (hf : su2IsSmoothC f) : Continuous f := by
  have h : f = fun q : SU2 ↦ su2ExtC f q.1 := by ext q; exact (su2ExtC_coe f q).symm
  rw [h]
  exact hf.continuousOn.comp_continuous continuous_subtype_val fun q ↦ by
    intro h0; have := q.2; rw [h0, norm_zero] at this; norm_num at this

lemma su2IsSmoothR_mul {u v : SU2 → ℝ} (hu : su2IsSmoothR u) (hv : su2IsSmoothR v) :
    su2IsSmoothR (fun q ↦ u q * v q) := by
  refine (hu.mul hv).congr fun x hx ↦ ?_
  have hx' : x ≠ 0 := hx
  simp [su2ExtR, hx']

/-! ### 3. Left-invariant orthonormal vector fields `L_k` and Laplacian on `SU2` -/

/-- Basis imaginary quaternion `e_{k+1} ∈ ℝ⁴` for `k : Fin 3`. -/
noncomputable def su2BasisImag (k : Fin 3) : Vec4 :=
  match k with
  | ⟨0, _⟩ => mkVec4 0 1 0 0
  | ⟨1, _⟩ => mkVec4 0 0 1 0
  | ⟨2, _⟩ => mkVec4 0 0 0 1

/-- Left-invariant tangent vector field `X_k(x) = (1/2) (x · e_{k+1})` on `ℝ⁴`, linear in `x`. -/
noncomputable def su2TangentCLM (k : Fin 3) : Vec4 →L[ℝ] Vec4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ (1 / 2 : ℝ) • qmulVec x (su2BasisImag k)
      map_add' := fun x y ↦ by ext i; fin_cases k <;> fin_cases i <;> simp [qmulVec, su2BasisImag, mkVec4] <;> ring
      map_smul' := fun c x ↦ by ext i; fin_cases k <;> fin_cases i <;> simp [qmulVec, su2BasisImag, mkVec4] <;> ring }

lemma su2ExpMap_curve_hasDerivAt (k : Fin 3) (x : Vec4) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ qmulVec x (su2ExpMap k s).1)
      (su2TangentCLM k (qmulVec x (su2ExpMap k t).1)) t := by
  have h1 : ∀ s : ℝ, qmulVec x (su2ExpMap k s).1 =
      Real.cos (s / 2) • x + Real.sin (s / 2) • qmulVec x (su2BasisImag k) := by
    intro s
    ext i
    fin_cases k <;> fin_cases i <;>
      simp [qmulVec, su2ExpMap, su2BasisImag, mkVec4] <;> ring
  have h2 : su2TangentCLM k (qmulVec x (su2ExpMap k t).1) =
      (-(Real.sin (t / 2)) / 2) • x + (Real.cos (t / 2) / 2) • qmulVec x (su2BasisImag k) := by
    ext i
    fin_cases k <;> fin_cases i <;>
      simp [qmulVec, su2ExpMap, su2TangentCLM, su2BasisImag, mkVec4] <;> ring
  have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (s / 2)) (-(Real.sin (t / 2)) / 2) t := by
    have h := (Real.hasDerivAt_cos (t / 2)).comp t ((hasDerivAt_id t).div_const 2)
    exact h.congr_deriv (by ring)
  have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (s / 2)) (Real.cos (t / 2) / 2) t := by
    have h := (Real.hasDerivAt_sin (t / 2)).comp t ((hasDerivAt_id t).div_const 2)
    exact h.congr_deriv (by ring)
  rw [h2]
  simp_rw [h1]
  exact (hcos.smul_const x).add (hsin.smul_const (qmulVec x (su2BasisImag k)))

/-- Left-invariant directional derivative `L_k f h = d/dt|_{t=0} f(h · exp(t X_k))` (real). -/
noncomputable def su2DerivR (k : Fin 3) (f : SU2 → ℝ) (h : SU2) : ℝ :=
  deriv (fun t : ℝ ↦ f (h * su2ExpMap k t)) 0

/-- Left-invariant directional derivative `L_k f h = d/dt|_{t=0} f(h · exp(t X_k))` (complex). -/
noncomputable def su2DerivC (k : Fin 3) (f : SU2 → ℂ) (h : SU2) : ℂ :=
  deriv (fun t : ℝ ↦ f (h * su2ExpMap k t)) 0

lemma hasDerivAt_su2ExtR_curve {f : SU2 → ℝ} (hf : ContDiffOn ℝ 1 (su2ExtR f) {x : Vec4 | x ≠ 0})
    (k : Fin 3) (h : SU2) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f (h * su2ExpMap k s))
      (fderiv ℝ (su2ExtR f) (h * su2ExpMap k t).1 (su2TangentCLM k (h * su2ExpMap k t).1)) t := by
  have heq : (fun s : ℝ ↦ f (h * su2ExpMap k s)) =
      (fun s : ℝ ↦ su2ExtR f (qmulVec h.1 (su2ExpMap k s).1)) := by
    ext s; exact (su2ExtR_coe f (h * su2ExpMap k s)).symm
  rw [heq]
  have hne : (h * su2ExpMap k t).1 ≠ 0 := by
    intro h0; have := (h * su2ExpMap k t).2; rw [h0, norm_zero] at this; norm_num at this
  have hdiff : DifferentiableAt ℝ (su2ExtR f) (h * su2ExpMap k t).1 :=
    (hf.differentiableOn (by norm_num)).differentiableAt (isOpen_ne.mem_nhds hne)
  exact hdiff.hasFDerivAt.comp_hasDerivAt t (su2ExpMap_curve_hasDerivAt k h.1 t)

lemma hasDerivAt_su2ExtC_curve {f : SU2 → ℂ} (hf : ContDiffOn ℝ 1 (su2ExtC f) {x : Vec4 | x ≠ 0})
    (k : Fin 3) (h : SU2) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f (h * su2ExpMap k s))
      (fderiv ℝ (su2ExtC f) (h * su2ExpMap k t).1 (su2TangentCLM k (h * su2ExpMap k t).1)) t := by
  have heq : (fun s : ℝ ↦ f (h * su2ExpMap k s)) =
      (fun s : ℝ ↦ su2ExtC f (qmulVec h.1 (su2ExpMap k s).1)) := by
    ext s; exact (su2ExtC_coe f (h * su2ExpMap k s)).symm
  rw [heq]
  have hne : (h * su2ExpMap k t).1 ≠ 0 := by
    intro h0; have := (h * su2ExpMap k t).2; rw [h0, norm_zero] at this; norm_num at this
  have hdiff : DifferentiableAt ℝ (su2ExtC f) (h * su2ExpMap k t).1 :=
    (hf.differentiableOn (by norm_num)).differentiableAt (isOpen_ne.mem_nhds hne)
  exact hdiff.hasFDerivAt.comp_hasDerivAt t (su2ExpMap_curve_hasDerivAt k h.1 t)

lemma su2DerivR_eq_fderiv {f : SU2 → ℝ} (hf : ContDiffOn ℝ 1 (su2ExtR f) {x : Vec4 | x ≠ 0})
    (k : Fin 3) (h : SU2) :
    su2DerivR k f h = fderiv ℝ (su2ExtR f) h.1 (su2TangentCLM k h.1) := by
  have hd := hasDerivAt_su2ExtR_curve hf k h 0
  rw [su2ExpMap_zero, mul_one] at hd
  exact hd.deriv

lemma su2DerivC_eq_fderiv {f : SU2 → ℂ} (hf : ContDiffOn ℝ 1 (su2ExtC f) {x : Vec4 | x ≠ 0})
    (k : Fin 3) (h : SU2) :
    su2DerivC k f h = fderiv ℝ (su2ExtC f) h.1 (su2TangentCLM k h.1) := by
  have hd := hasDerivAt_su2ExtC_curve hf k h 0
  rw [su2ExpMap_zero, mul_one] at hd
  exact hd.deriv

lemma hasDerivAt_su2DerivR_shift {f : SU2 → ℝ} (hf : ContDiffOn ℝ 1 (su2ExtR f) {x : Vec4 | x ≠ 0})
    (k : Fin 3) (h : SU2) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f (h * su2ExpMap k s)) (su2DerivR k f (h * su2ExpMap k t)) t := by
  rw [su2DerivR_eq_fderiv hf k (h * su2ExpMap k t)]
  exact hasDerivAt_su2ExtR_curve hf k h t

lemma hasDerivAt_su2DerivC_shift {f : SU2 → ℂ} (hf : ContDiffOn ℝ 1 (su2ExtC f) {x : Vec4 | x ≠ 0})
    (k : Fin 3) (h : SU2) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f (h * su2ExpMap k s)) (su2DerivC k f (h * su2ExpMap k t)) t := by
  rw [su2DerivC_eq_fderiv hf k (h * su2ExpMap k t)]
  exact hasDerivAt_su2ExtC_curve hf k h t

lemma fderiv_su2ExtR_smul_pos {f : SU2 → ℝ} (hf : ContDiffOn ℝ 1 (su2ExtR f) {x : Vec4 | x ≠ 0})
    {x : Vec4} (hx : x ≠ 0) {r : ℝ} (hr : 0 < r) (v : Vec4) :
    fderiv ℝ (su2ExtR f) (r • x) (r • v) = fderiv ℝ (su2ExtR f) x v := by
  have hrx : r • x ≠ 0 := smul_ne_zero hr.ne' hx
  have hdiff_rx : DifferentiableAt ℝ (su2ExtR f) (r • x) :=
    (hf.differentiableOn (by norm_num)).differentiableAt (isOpen_ne.mem_nhds hrx)
  have hdiff_x : DifferentiableAt ℝ (su2ExtR f) x :=
    (hf.differentiableOn (by norm_num)).differentiableAt (isOpen_ne.mem_nhds hx)
  have hcomp : HasFDerivAt (fun y : Vec4 ↦ su2ExtR f (r • y))
      ((fderiv ℝ (su2ExtR f) (r • x)).comp (r • ContinuousLinearMap.id ℝ Vec4)) x :=
    hdiff_rx.hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul r)
  have hev : (fun y : Vec4 ↦ su2ExtR f (r • y)) =ᶠ[nhds x] su2ExtR f := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact su2ExtR_smul_pos f hy hr
  have hcomp2 : HasFDerivAt (fun y : Vec4 ↦ su2ExtR f (r • y)) (fderiv ℝ (su2ExtR f) x) x :=
    hdiff_x.hasFDerivAt.congr_of_eventuallyEq hev
  have heq := hcomp.unique hcomp2
  simpa using congr_arg (fun L : Vec4 →L[ℝ] _ ↦ L v) heq

lemma fderiv_su2ExtC_smul_pos {f : SU2 → ℂ} (hf : ContDiffOn ℝ 1 (su2ExtC f) {x : Vec4 | x ≠ 0})
    {x : Vec4} (hx : x ≠ 0) {r : ℝ} (hr : 0 < r) (v : Vec4) :
    fderiv ℝ (su2ExtC f) (r • x) (r • v) = fderiv ℝ (su2ExtC f) x v := by
  have hrx : r • x ≠ 0 := smul_ne_zero hr.ne' hx
  have hdiff_rx : DifferentiableAt ℝ (su2ExtC f) (r • x) :=
    (hf.differentiableOn (by norm_num)).differentiableAt (isOpen_ne.mem_nhds hrx)
  have hdiff_x : DifferentiableAt ℝ (su2ExtC f) x :=
    (hf.differentiableOn (by norm_num)).differentiableAt (isOpen_ne.mem_nhds hx)
  have hcomp : HasFDerivAt (fun y : Vec4 ↦ su2ExtC f (r • y))
      ((fderiv ℝ (su2ExtC f) (r • x)).comp (r • ContinuousLinearMap.id ℝ Vec4)) x :=
    hdiff_rx.hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul r)
  have hev : (fun y : Vec4 ↦ su2ExtC f (r • y)) =ᶠ[nhds x] su2ExtC f := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact su2ExtC_smul_pos f hy hr
  have hcomp2 : HasFDerivAt (fun y : Vec4 ↦ su2ExtC f (r • y)) (fderiv ℝ (su2ExtC f) x) x :=
    hdiff_x.hasFDerivAt.congr_of_eventuallyEq hev
  have heq := hcomp.unique hcomp2
  simpa using congr_arg (fun L : Vec4 →L[ℝ] _ ↦ L v) heq

lemma su2ExtR_su2DerivR_eq {f : SU2 → ℝ} (hf : ContDiffOn ℝ 1 (su2ExtR f) {x : Vec4 | x ≠ 0})
    (k : Fin 3) {x : Vec4} (hx : x ≠ 0) :
    su2ExtR (su2DerivR k f) x = fderiv ℝ (su2ExtR f) x (su2TangentCLM k x) := by
  rw [su2ExtR_of_ne_zero _ hx, su2DerivR_eq_fderiv hf k (normalizeVec4 x hx)]
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hsmul : ‖x‖ • (normalizeVec4 x hx).1 = x := by
    simp [normalizeVec4, smul_smul, mul_inv_cancel₀ hpos.ne']
  have h1 := fderiv_su2ExtR_smul_pos hf (x := (normalizeVec4 x hx).1)
    (by intro h0; have := (normalizeVec4 x hx).2; rw [h0, norm_zero] at this; norm_num at this)
    hpos (su2TangentCLM k (normalizeVec4 x hx).1)
  rw [hsmul, ← map_smul, hsmul] at h1
  exact h1.symm

lemma su2ExtC_su2DerivC_eq {f : SU2 → ℂ} (hf : ContDiffOn ℝ 1 (su2ExtC f) {x : Vec4 | x ≠ 0})
    (k : Fin 3) {x : Vec4} (hx : x ≠ 0) :
    su2ExtC (su2DerivC k f) x = fderiv ℝ (su2ExtC f) x (su2TangentCLM k x) := by
  rw [su2ExtC_of_ne_zero _ hx, su2DerivC_eq_fderiv hf k (normalizeVec4 x hx)]
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hsmul : ‖x‖ • (normalizeVec4 x hx).1 = x := by
    simp [normalizeVec4, smul_smul, mul_inv_cancel₀ hpos.ne']
  have h1 := fderiv_su2ExtC_smul_pos hf (x := (normalizeVec4 x hx).1)
    (by intro h0; have := (normalizeVec4 x hx).2; rw [h0, norm_zero] at this; norm_num at this)
    hpos (su2TangentCLM k (normalizeVec4 x hx).1)
  rw [hsmul, ← map_smul, hsmul] at h1
  exact h1.symm

lemma contDiffOn_su2ExtR_su2DerivR {f : SU2 → ℝ} (hf : su2IsSmoothR f) (k : Fin 3) :
    ContDiffOn ℝ 1 (su2ExtR (su2DerivR k f)) {x : Vec4 | x ≠ 0} := by
  have h1 : ContDiffOn ℝ 1 (su2ExtR f) {x : Vec4 | x ≠ 0} := hf.of_le (by norm_num)
  have hfd : ContDiffOn ℝ 1 (fderiv ℝ (su2ExtR f)) {x : Vec4 | x ≠ 0} := by
    have := hf.fderiv_of_isOpen isOpen_ne (m := 1) (by norm_num)
    exact this
  have hcomp : ContDiffOn ℝ 1 (fun x : Vec4 ↦ fderiv ℝ (su2ExtR f) x (su2TangentCLM k x))
      {x : Vec4 | x ≠ 0} :=
    hfd.clm_apply (su2TangentCLM k).contDiff.contDiffOn
  exact hcomp.congr fun x hx ↦ su2ExtR_su2DerivR_eq h1 k hx

lemma contDiffOn_su2ExtC_su2DerivC {f : SU2 → ℂ} (hf : su2IsSmoothC f) (k : Fin 3) :
    ContDiffOn ℝ 1 (su2ExtC (su2DerivC k f)) {x : Vec4 | x ≠ 0} := by
  have h1 : ContDiffOn ℝ 1 (su2ExtC f) {x : Vec4 | x ≠ 0} := hf.of_le (by norm_num)
  have hfd : ContDiffOn ℝ 1 (fderiv ℝ (su2ExtC f)) {x : Vec4 | x ≠ 0} :=
    hf.fderiv_of_isOpen isOpen_ne (m := 1) (by norm_num)
  have hcomp : ContDiffOn ℝ 1 (fun x : Vec4 ↦ fderiv ℝ (su2ExtC f) x (su2TangentCLM k x))
      {x : Vec4 | x ≠ 0} :=
    hfd.clm_apply (su2TangentCLM k).contDiff.contDiffOn
  exact hcomp.congr fun x hx ↦ su2ExtC_su2DerivC_eq h1 k hx

lemma continuous_su2DerivR {f : SU2 → ℝ} (hf : ContDiffOn ℝ 1 (su2ExtR f) {x : Vec4 | x ≠ 0})
    (k : Fin 3) : Continuous (su2DerivR k f) := by
  have hfd : ContinuousOn (fderiv ℝ (su2ExtR f)) {x : Vec4 | x ≠ 0} :=
    (hf.fderiv_of_isOpen isOpen_ne (m := 0) (by norm_num)).continuousOn
  have hcont : ContinuousOn (fun x : Vec4 ↦ fderiv ℝ (su2ExtR f) x (su2TangentCLM k x))
      {x : Vec4 | x ≠ 0} :=
    hfd.clm_apply (su2TangentCLM k).continuous.continuousOn
  have heq : su2DerivR k f = fun h : SU2 ↦ fderiv ℝ (su2ExtR f) h.1 (su2TangentCLM k h.1) := by
    ext h; exact su2DerivR_eq_fderiv hf k h
  rw [heq]
  exact hcont.comp_continuous continuous_subtype_val fun q ↦ by
    intro h0; have := q.2; rw [h0, norm_zero] at this; norm_num at this

lemma continuous_su2DerivC {f : SU2 → ℂ} (hf : ContDiffOn ℝ 1 (su2ExtC f) {x : Vec4 | x ≠ 0})
    (k : Fin 3) : Continuous (su2DerivC k f) := by
  have hfd : ContinuousOn (fderiv ℝ (su2ExtC f)) {x : Vec4 | x ≠ 0} :=
    (hf.fderiv_of_isOpen isOpen_ne (m := 0) (by norm_num)).continuousOn
  have hcont : ContinuousOn (fun x : Vec4 ↦ fderiv ℝ (su2ExtC f) x (su2TangentCLM k x))
      {x : Vec4 | x ≠ 0} :=
    hfd.clm_apply (su2TangentCLM k).continuous.continuousOn
  have heq : su2DerivC k f = fun h : SU2 ↦ fderiv ℝ (su2ExtC f) h.1 (su2TangentCLM k h.1) := by
    ext h; exact su2DerivC_eq_fderiv hf k h
  rw [heq]
  exact hcont.comp_continuous continuous_subtype_val fun q ↦ by
    intro h0; have := q.2; rw [h0, norm_zero] at this; norm_num at this

/-! ### 4. Divergence theorem on `SU2` (`∫ L_k F d(su2Vol) = 0`) -/

lemma integral_su2DerivR_eq_zero {F : SU2 → ℝ} (hF : ContDiffOn ℝ 1 (su2ExtR F) {x : Vec4 | x ≠ 0})
    (k : Fin 3) : ∫ h, su2DerivR k F h ∂su2Vol = 0 := by
  have hF_cont : Continuous F := by
    have h : F = fun q : SU2 ↦ su2ExtR F q.1 := by ext q; exact (su2ExtR_coe F q).symm
    rw [h]
    exact hF.continuousOn.comp_continuous continuous_subtype_val fun q ↦ by
      intro h0; have := q.2; rw [h0, norm_zero] at this; norm_num at this
  have hdF_cont : Continuous (su2DerivR k F) := continuous_su2DerivR hF k
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hdF_cont.continuousOn
  have hM_nonneg : 0 ≤ max M 0 := le_max_right M 0
  have hconst : (fun t : ℝ ↦ ∫ h, F (h * su2ExpMap k t) ∂su2Vol) =
      fun _ ↦ ∫ h, F h ∂su2Vol := by
    ext t; exact integral_mul_right_su2Vol (su2ExpMap k t) F
  have hd_const : HasDerivAt (fun t : ℝ ↦ ∫ h, F (h * su2ExpMap k t) ∂su2Vol) 0 0 := by
    rw [hconst]; exact hasDerivAt_const 0 _
  have hcont_shift : ∀ t : ℝ, Continuous (fun h : SU2 ↦ F (h * su2ExpMap k t)) := fun t ↦
    hF_cont.comp (continuous_id.mul continuous_const)
  have hd_int : HasDerivAt (fun t : ℝ ↦ ∫ h, F (h * su2ExpMap k t) ∂su2Vol)
      (∫ h, su2DerivR k F (h * su2ExpMap k 0) ∂su2Vol) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun t h ↦ F (h * su2ExpMap k t))
      (F' := fun t h ↦ su2DerivR k F (h * su2ExpMap k t))
      (bound := fun _ ↦ max M 0)
      (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
      ?_ ?_ ?_ ?_ ?_ ?_).2
    · exact Filter.Eventually.of_forall fun t ↦ (hcont_shift t).aestronglyMeasurable
    · exact (hcont_shift 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · exact (hdF_cont.comp (continuous_id.mul continuous_const)).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun h t _ ↦
        (hM (h * su2ExpMap k t) (Set.mem_univ _)).trans (le_max_left M 0)
    · exact integrable_const (max M 0)
    · exact Filter.Eventually.of_forall fun h t _ ↦ hasDerivAt_su2DerivR_shift hF k h t
  have heq := hd_int.unique hd_const
  simpa [su2ExpMap_zero] using heq

lemma integral_su2DerivC_eq_zero {F : SU2 → ℂ} (hF : ContDiffOn ℝ 1 (su2ExtC F) {x : Vec4 | x ≠ 0})
    (k : Fin 3) : ∫ h, su2DerivC k F h ∂su2Vol = 0 := by
  have hF_cont : Continuous F := by
    have h : F = fun q : SU2 ↦ su2ExtC F q.1 := by ext q; exact (su2ExtC_coe F q).symm
    rw [h]
    exact hF.continuousOn.comp_continuous continuous_subtype_val fun q ↦ by
      intro h0; have := q.2; rw [h0, norm_zero] at this; norm_num at this
  have hdF_cont : Continuous (su2DerivC k F) := continuous_su2DerivC hF k
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hdF_cont.continuousOn
  have hconst : (fun t : ℝ ↦ ∫ h, F (h * su2ExpMap k t) ∂su2Vol) =
      fun _ ↦ ∫ h, F h ∂su2Vol := by
    ext t; exact integral_mul_right_su2Vol (su2ExpMap k t) F
  have hd_const : HasDerivAt (fun t : ℝ ↦ ∫ h, F (h * su2ExpMap k t) ∂su2Vol) 0 0 := by
    rw [hconst]; exact hasDerivAt_const 0 _
  have hcont_shift : ∀ t : ℝ, Continuous (fun h : SU2 ↦ F (h * su2ExpMap k t)) := fun t ↦
    hF_cont.comp (continuous_id.mul continuous_const)
  have hd_int : HasDerivAt (fun t : ℝ ↦ ∫ h, F (h * su2ExpMap k t) ∂su2Vol)
      (∫ h, su2DerivC k F (h * su2ExpMap k 0) ∂su2Vol) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun t h ↦ F (h * su2ExpMap k t))
      (F' := fun t h ↦ su2DerivC k F (h * su2ExpMap k t))
      (bound := fun _ ↦ max M 0)
      (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
      ?_ ?_ ?_ ?_ ?_ ?_).2
    · exact Filter.Eventually.of_forall fun t ↦ (hcont_shift t).aestronglyMeasurable
    · exact (hcont_shift 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · exact (hdF_cont.comp (continuous_id.mul continuous_const)).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun h t _ ↦
        (hM (h * su2ExpMap k t) (Set.mem_univ _)).trans (le_max_left M 0)
    · exact integrable_const (max M 0)
    · exact Filter.Eventually.of_forall fun h t _ ↦ hasDerivAt_su2DerivC_shift hF k h t
  have heq := hd_int.unique hd_const
  simpa [su2ExpMap_zero] using heq

/-! ### 5. Smooth polar decomposition and constant-of-zero-gradient on `SU2` -/

lemma su2_smooth_polar {f : SU2 → ℂ} {α : SU2 → ℝ}
    (hf : su2IsSmoothC f) (hne : ∀ p, f p ≠ 0) (hα_cont : Continuous α)
    (hpolar : ∀ p, f p = (‖f p‖ : ℂ) * Complex.exp (Complex.I * (α p : ℂ))) :
    su2IsSmoothR (fun p ↦ ‖f p‖) ∧ su2IsSmoothR α := by
  have hr_smooth : su2IsSmoothR (fun p ↦ ‖f p‖) := by
    have hnorm : ContDiffOn ℝ 2 (fun x : Vec4 ↦ ‖su2ExtC f x‖) {x : Vec4 | x ≠ 0} := by
      refine hf.norm ℝ fun x hx ↦ ?_
      rw [su2ExtC_of_ne_zero f hx]
      exact hne _
    refine hnorm.congr fun x hx ↦ ?_
    have hx' : x ≠ 0 := hx
    simp [su2ExtR, su2ExtC, hx']
  refine ⟨hr_smooth, ?_⟩
  -- For `α`, show `ContDiffAt ℝ 2 (su2ExtR α) x0` at every `x0 ≠ 0` via `Real.arctan`.
  intro x0 hx0
  have hx0' : x0 ≠ 0 := hx0
  refine ContDiffAt.contDiffWithinAt ?_
  set w0 : ℂ := su2ExtC f x0
  have hw0_ne : w0 ≠ 0 := by dsimp [w0]; rw [su2ExtC_of_ne_zero f hx0']; exact hne _
  have hratio_cont : ContinuousAt (fun x : Vec4 ↦ su2ExtC f x / w0) x0 :=
    ((hf.continuousOn.continuousAt (isOpen_ne.mem_nhds hx0')).div_const w0)
  have hratio_x0 : su2ExtC f x0 / w0 = 1 := div_self hw0_ne
  have hre_cont : ContinuousAt (fun x : Vec4 ↦ (su2ExtC f x / w0).re) x0 :=
    Complex.continuous_re.continuousAt.comp hratio_cont
  have hre_pos0 : (0 : ℝ) < (su2ExtC f x0 / w0).re := by rw [hratio_x0]; norm_num
  have hnhds : ∀ᶠ x in nhds x0, x ≠ 0 ∧ (0 : ℝ) < (su2ExtC f x / w0).re :=
    Filter.inter_mem (isOpen_ne.mem_nhds hx0')
      (hre_cont.preimage_mem_nhds (isOpen_Ioi.mem_nhds hre_pos0))
  rcases Metric.mem_nhds_iff.mp hnhds with ⟨δ, hδ_pos, hball⟩
  set g : Vec4 → ℝ := fun x ↦ su2ExtR α x0 + Real.arctan ((su2ExtC f x / w0).im / (su2ExtC f x / w0).re)
  have hg_smooth : ContDiffAt ℝ 2 g x0 := by
    have hf_at : ContDiffAt ℝ 2 (su2ExtC f) x0 := hf.contDiffAt (isOpen_ne.mem_nhds hx0')
    have hdiv_at : ContDiffAt ℝ 2 (fun x : Vec4 ↦ su2ExtC f x / w0) x0 := hf_at.div_const w0
    have hre_at : ContDiffAt ℝ 2 (fun x : Vec4 ↦ (su2ExtC f x / w0).re) x0 :=
      Complex.reCLM.contDiff.contDiffAt.comp x0 hdiv_at
    have him_at : ContDiffAt ℝ 2 (fun x : Vec4 ↦ (su2ExtC f x / w0).im) x0 :=
      Complex.imCLM.contDiff.contDiffAt.comp x0 hdiv_at
    have hq_at : ContDiffAt ℝ 2 (fun x : Vec4 ↦ (su2ExtC f x / w0).im / (su2ExtC f x / w0).re) x0 :=
      him_at.div hre_at hre_pos0.ne'
    exact contDiffAt_const.add (Real.contDiff_arctan.contDiffAt.comp x0 hq_at)
  -- Show `su2ExtR α = g` on `Metric.ball x0 δ` (connected) by continuity + `exp(i(α - g)) = 1`.
  have heq_ball : ∀ x ∈ Metric.ball x0 δ, su2ExtR α x = g x := by
    have hα_ball : ContinuousOn (su2ExtR α) (Metric.ball x0 δ) := by
      have hsub : Metric.ball x0 δ ⊆ {x : Vec4 | x ≠ 0} := fun x hx ↦ (hball hx).1
      have hcont : ContinuousOn (fun x : Vec4 ↦ α (projSU2 x)) {x : Vec4 | x ≠ 0} :=
        hα_cont.comp_continuousOn continuousOn_projSU2
      refine (hcont.mono hsub).congr fun x hx ↦ ?_
      have hx' : x ≠ 0 := (hball hx).1
      simp [su2ExtR, projSU2, hx']
    have hg_ball : ContinuousOn g (Metric.ball x0 δ) := by
      have hsub : Metric.ball x0 δ ⊆ {x : Vec4 | x ≠ 0} := fun x hx ↦ (hball hx).1
      have hrc : ContinuousOn (fun x : Vec4 ↦ su2ExtC f x / w0) (Metric.ball x0 δ) :=
        (hf.continuousOn.mono hsub).div_const w0
      refine continuousOn_const.add ?_
      refine Real.continuous_arctan.comp_continuousOn ?_
      exact (Complex.continuous_im.comp_continuousOn hrc).div
        (Complex.continuous_re.comp_continuousOn hrc) fun x hx ↦ (hball hx).2.ne'
    have hdiff_cont : ContinuousOn (fun x : Vec4 ↦ (su2ExtR α x - g x) / (2 * Real.pi)) (Metric.ball x0 δ) :=
      (hα_ball.sub hg_ball).div_const _
    have hdiff_int : ∀ x ∈ Metric.ball x0 δ, ∃ k : ℤ, (su2ExtR α x - g x) / (2 * Real.pi) = k := by
      intro x hx
      have hx_ne : x ≠ 0 := (hball hx).1
      have hre_pos : (0 : ℝ) < (su2ExtC f x / w0).re := (hball hx).2
      have hpx := hpolar (normalizeVec4 x hx_ne)
      have hpx0 := hpolar (normalizeVec4 x0 hx0')
      have hfx : su2ExtC f x = (‖su2ExtC f x‖ : ℂ) * Complex.exp (Complex.I * (su2ExtR α x : ℂ)) := by
        simpa [su2ExtC, su2ExtR, hx_ne] using hpx
      have hfx0 : w0 = (‖w0‖ : ℂ) * Complex.exp (Complex.I * (su2ExtR α x0 : ℂ)) := by
        simpa [w0, su2ExtC, su2ExtR, hx0'] using hpx0
      set z : ℂ := su2ExtC f x / w0
      have hz_re_pos : 0 < z.re := hre_pos
      have hz_norm_pos : 0 < ‖z‖ := by
        have hnz : z ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hz_re_pos; exact lt_irrefl 0 hz_re_pos
        exact norm_pos_iff.mpr hnz
      have hz_polar : z = (‖z‖ : ℂ) * Complex.exp (Complex.I * (Real.arctan (z.im / z.re) : ℂ)) := by
        set t : ℝ := z.im / z.re
        have h1t : 0 < 1 + t ^ 2 := by positivity
        have hsq : Real.sqrt (1 + t ^ 2) = ‖z‖ / z.re := by
          have h1 : 1 + t ^ 2 = (‖z‖ / z.re) ^ 2 := by
            have hnsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
              rw [Complex.sq_norm, Complex.normSq_apply]; ring
            dsimp [t]
            rw [div_pow, div_pow, hnsq]
            field_simp [hz_re_pos.ne']
          rw [h1, Real.sqrt_sq (div_nonneg (norm_nonneg z) hz_re_pos.le)]
        apply Complex.ext
        · rw [mul_comm Complex.I, Complex.exp_mul_I]
          simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
            Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
            Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
            zero_mul, mul_zero, one_mul, sub_zero, add_zero]
          rw [Real.cos_arctan, hsq]
          field_simp [hz_re_pos.ne', hz_norm_pos.ne']
        · rw [mul_comm Complex.I, Complex.exp_mul_I]
          simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
            Complex.add_im, Complex.mul_re, Complex.I_re, Complex.I_im,
            Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
            zero_mul, mul_zero, one_mul, sub_zero, add_zero, zero_add]
          rw [Real.sin_arctan, hsq]
          dsimp [t]
          field_simp [hz_re_pos.ne', hz_norm_pos.ne']
      have hexp_eq : Complex.exp (Complex.I * ((su2ExtR α x - g x : ℝ) : ℂ)) = 1 := by
        have h1 : z = ((‖su2ExtC f x‖ / ‖w0‖ : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((su2ExtR α x - su2ExtR α x0 : ℝ) : ℂ)) := by
          change su2ExtC f x / w0 = _
          conv_lhs => rw [hfx, hfx0]
          rw [mul_div_mul_comm, ← Complex.exp_sub]
          congr 1
          · push_cast; rfl
          · congr 1; push_cast; ring
        have h3 : ((‖su2ExtC f x‖ / ‖w0‖ : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((su2ExtR α x - su2ExtR α x0 : ℝ) : ℂ)) =
            ((‖su2ExtC f x‖ / ‖w0‖ : ℝ) : ℂ) *
            Complex.exp (Complex.I * (Real.arctan (z.im / z.re) : ℂ)) := by
          rw [← h1, ← norm_div]; exact hz_polar
        have hnz : ((‖su2ExtC f x‖ / ‖w0‖ : ℝ) : ℂ) ≠ 0 := by
          rw [Complex.ofReal_ne_zero]
          exact div_ne_zero (norm_ne_zero_iff.mpr (by rw [su2ExtC_of_ne_zero f hx_ne]; exact hne _))
            (norm_ne_zero_iff.mpr hw0_ne)
        have h4 := mul_left_cancel₀ hnz h3
        have h5 : Complex.I * ((su2ExtR α x - g x : ℝ) : ℂ) =
            Complex.I * ((su2ExtR α x - su2ExtR α x0 : ℝ) : ℂ) -
            Complex.I * (Real.arctan (z.im / z.re) : ℂ) := by
          simp only [g, z]; push_cast; ring
        rw [h5, Complex.exp_sub, h4, div_self (Complex.exp_ne_zero _)]
      rw [Complex.exp_eq_one_iff] at hexp_eq
      rcases hexp_eq with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have hk_im := congr_arg Complex.im hk
      simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
        zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero,
        Complex.intCast_re, Complex.intCast_im] at hk_im
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      rw [div_eq_iff h2pi]
      linarith
    have h0_val : (su2ExtR α x0 - g x0) / (2 * Real.pi) = 0 := by
      simp [g, hratio_x0]
    have hpre : IsPreconnected (Metric.ball x0 δ) := (convex_ball x0 δ).isPreconnected
    have himg_pre := hpre.image _ hdiff_cont
    have hsub_int : (fun x : Vec4 ↦ (su2ExtR α x - g x) / (2 * Real.pi)) '' Metric.ball x0 δ ⊆
        Set.range (Int.cast : ℤ → ℝ) := by
      rintro _ ⟨x, hx, rfl⟩
      rcases hdiff_int x hx with ⟨k, hk⟩
      exact ⟨k, hk.symm⟩
    intro x hx
    have hmem0 : (0 : ℝ) ∈ (fun x : Vec4 ↦ (su2ExtR α x - g x) / (2 * Real.pi)) '' Metric.ball x0 δ :=
      ⟨x0, Metric.mem_ball_self hδ_pos, h0_val⟩
    have hmemx : (su2ExtR α x - g x) / (2 * Real.pi) ∈
        (fun x : Vec4 ↦ (su2ExtR α x - g x) / (2 * Real.pi)) '' Metric.ball x0 δ :=
      ⟨x, hx, rfl⟩
    by_contra hne_val
    have hdiff_ne : (su2ExtR α x - g x) / (2 * Real.pi) ≠ 0 := by
      intro h0
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have := (div_eq_zero_iff.mp h0).resolve_right h2pi
      exact hne_val (sub_eq_zero.mp this)
    rcases hdiff_int x hx with ⟨k, hk⟩
    have hk_ne : k ≠ 0 := by intro hk0; rw [hk0, Int.cast_zero] at hk; exact hdiff_ne hk
    have hsplit := himg_pre (Set.Iio (1 / 2 : ℝ)) (Set.Ioi (1 / 2 : ℝ)) isOpen_Iio isOpen_Ioi
    by_cases hk_pos : 0 < k
    · have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
      have hcov : (fun x : Vec4 ↦ (su2ExtR α x - g x) / (2 * Real.pi)) '' Metric.ball x0 δ ⊆
          Set.Iio (1 / 2 : ℝ) ∪ Set.Ioi (1 / 2 : ℝ) := by
        intro y hy
        rcases hsub_int hy with ⟨m, rfl⟩
        by_cases hm : m ≤ 0
        · left; have : (m : ℝ) ≤ 0 := by exact_mod_cast hm
          show (m : ℝ) < 1 / 2; linarith
        · right; have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr (not_le.mp hm)
          show (1 / 2 : ℝ) < (m : ℝ); linarith
      rcases hsplit hcov ⟨0, hmem0, by show (0 : ℝ) < 1 / 2; norm_num⟩
          ⟨(k : ℝ), by rwa [← hk], by show (1 / 2 : ℝ) < (k : ℝ); linarith⟩ with ⟨y, _, hy1, hy2⟩
      exact lt_asymm (Set.mem_Iio.mp hy1) (Set.mem_Ioi.mp hy2)
    · have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt (lt_of_le_of_ne (not_lt.mp hk_pos) hk_ne)
      have hsplit2 := himg_pre (Set.Iio (-1 / 2 : ℝ)) (Set.Ioi (-1 / 2 : ℝ)) isOpen_Iio isOpen_Ioi
      have hcov : (fun x : Vec4 ↦ (su2ExtR α x - g x) / (2 * Real.pi)) '' Metric.ball x0 δ ⊆
          Set.Iio (-1 / 2 : ℝ) ∪ Set.Ioi (-1 / 2 : ℝ) := by
        intro y hy
        rcases hsub_int hy with ⟨m, rfl⟩
        by_cases hm : m < 0
        · left; have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm
          show (m : ℝ) < -1 / 2; linarith
        · right; have : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast not_lt.mp hm
          show (-1 / 2 : ℝ) < (m : ℝ); linarith
      rcases hsplit2 hcov ⟨(k : ℝ), by rwa [← hk], by show (k : ℝ) < -1 / 2; linarith⟩
          ⟨0, hmem0, by show (-1 / 2 : ℝ) < (0 : ℝ); norm_num⟩ with ⟨y, _, hy1, hy2⟩
      exact lt_asymm (Set.mem_Iio.mp hy1) (Set.mem_Ioi.mp hy2)
  exact hg_smooth.congr_of_eventuallyEq (Filter.eventually_of_mem (Metric.ball_mem_nhds x0 hδ_pos) heq_ball)

/-- On `SU2`, `∑_k (L_k α h)² = 0` everywhere implies `α` is constant. -/
lemma su2_const_of_gradNormSq_zero {α : SU2 → ℝ} (hα : su2IsSmoothR α)
    (hgrad : ∀ h : SU2, ∑ k : Fin 3, su2DerivR k α h * su2DerivR k α h = 0) :
    ∃ α₀ : ℝ, ∀ h : SU2, α h = α₀ := by
  have h1 : ContDiffOn ℝ 1 (su2ExtR α) {x : Vec4 | x ≠ 0} := hα.of_le (by norm_num)
  have hLk0 : ∀ (h : SU2) (k : Fin 3), su2DerivR k α h = 0 := by
    intro h k
    have hsum := hgrad h
    have hnonneg : ∀ j ∈ Finset.univ, 0 ≤ su2DerivR j α h * su2DerivR j α h :=
      fun j _ ↦ mul_self_nonneg _
    have hsq := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum k (Finset.mem_univ k)
    exact mul_self_eq_zero.mp hsq
  have hfderiv0 : ∀ x : Vec4, x ≠ 0 → fderiv ℝ (su2ExtR α) x = 0 := by
    intro x hx
    have hdiff : DifferentiableAt ℝ (su2ExtR α) x :=
      (h1.differentiableOn (by norm_num)).differentiableAt (isOpen_ne.mem_nhds hx)
    have hrad : fderiv ℝ (su2ExtR α) x x = 0 := by
      have hcurve : HasDerivAt (fun t : ℝ ↦ (1 + t) • x) x 0 := by
        simpa using ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hasDerivAt_id 0)).smul_const x
      have hcomp : HasDerivAt (fun t : ℝ ↦ su2ExtR α ((1 + t) • x)) (fderiv ℝ (su2ExtR α) x x) 0 := by
        have hx1 : (1 + (0 : ℝ)) • x = x := by simp
        have hd0 : HasFDerivAt (su2ExtR α) (fderiv ℝ (su2ExtR α) x) ((1 + (0 : ℝ)) • x) := by
          rw [hx1]; exact hdiff.hasFDerivAt
        exact hd0.comp_hasDerivAt 0 hcurve
      have hev : (fun t : ℝ ↦ su2ExtR α ((1 + t) • x)) =ᶠ[nhds (0 : ℝ)] fun _ ↦ su2ExtR α x := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
        exact su2ExtR_smul_pos α hx (by linarith [(abs_lt.mp ht).1])
      exact hcomp.unique ((hasDerivAt_const 0 (su2ExtR α x)).congr_of_eventuallyEq hev)
    have htan : ∀ k : Fin 3, fderiv ℝ (su2ExtR α) x (su2TangentCLM k x) = 0 := by
      intro k
      rw [← su2ExtR_su2DerivR_eq h1 k hx, su2ExtR_of_ne_zero _ hx]
      exact hLk0 (normalizeVec4 x hx) k
    ext w
    have hx2 : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 ≠ 0 := by
      rw [← norm_sq_vec4]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
    set c0 : ℝ := (w 0 * x 0 + w 1 * x 1 + w 2 * x 2 + w 3 * x 3) / (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)
    set c1 : ℝ := (w 0 * (-x 1) + w 1 * x 0 + w 2 * x 3 + w 3 * (-x 2)) / (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)
    set c2 : ℝ := (w 0 * (-x 2) + w 1 * (-x 3) + w 2 * x 0 + w 3 * x 1) / (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)
    set c3 : ℝ := (w 0 * (-x 3) + w 1 * x 2 + w 2 * (-x 1) + w 3 * x 0) / (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)
    have hw : w = c0 • x + (2 * c1) • su2TangentCLM 0 x + (2 * c2) • su2TangentCLM 1 x + (2 * c3) • su2TangentCLM 2 x := by
      ext i
      fin_cases i <;>
        simp [c0, c1, c2, c3, su2TangentCLM, su2BasisImag, qmulVec, mkVec4] <;>
        field_simp [hx2] <;> ring
    rw [hw]
    simp [map_add, map_smul, hrad, htan 0, htan 1, htan 2]
  have hloc : IsLocallyConstant α := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro p
    have hball_sub : Metric.ball p.1 (1 / 2) ⊆ {x : Vec4 | x ≠ 0} := by
      intro x hx h0
      rw [Metric.mem_ball, dist_eq_norm, h0, zero_sub, norm_neg, p.2] at hx
      norm_num at hx
    have hconst_ball : ∀ x ∈ Metric.ball p.1 (1 / 2), su2ExtR α x = su2ExtR α p.1 := by
      intro x hx
      refine Convex.is_const_of_fderivWithin_eq_zero (convex_ball p.1 (1 / 2))
        ((h1.differentiableOn (by norm_num)).mono hball_sub) ?_ hx
        (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))
      intro y hy
      rw [fderivWithin_of_isOpen Metric.isOpen_ball hy]
      exact hfderiv0 y (hball_sub hy)
    have hopen_nbhd : {q : SU2 | q.1 ∈ Metric.ball p.1 (1 / 2)} ∈ nhds p :=
      (Metric.isOpen_ball.preimage continuous_subtype_val).mem_nhds
        (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [hopen_nbhd] with q hq
    rw [← su2ExtR_coe α q, ← su2ExtR_coe α p]
    exact hconst_ball q.1 hq
  exact ⟨α 1, fun h ↦ congr_fun (hloc.eq_const 1) h⟩

/-! ### 6. Concrete `ClosedRiemannianLaplacian SU2` -/

/-- Concrete `ClosedRiemannianLaplacian` on `SU2 ≅ S³`. -/
noncomputable def su2Laplacian : ClosedRiemannianLaplacian SU2 where
  compact := inferInstance
  t2 := inferInstance
  connected := inferInstance
  simplyConnected := inferInstance
  locallyPathConnected := inferInstance
  borel := inferInstance
  vol := su2Vol
  vol_pos := su2Vol_isOpenPosMeasure
  vol_finite := su2Vol_isFiniteMeasure
  isSmoothR := su2IsSmoothR
  isSmoothC := su2IsSmoothC
  smoothR_continuous := su2IsSmoothR_continuous
  smoothC_continuous := su2IsSmoothC_continuous
  isSmoothR_mul := su2IsSmoothR_mul
  laplacian f h := ∑ k : Fin 3, su2DerivC k (su2DerivC k f) h
  laplacianR f h := ∑ k : Fin 3, su2DerivR k (su2DerivR k f) h
  gradInner u v h := ∑ k : Fin 3, su2DerivR k u h * su2DerivR k v h
  gradInner_nonneg α h := Finset.sum_nonneg fun k _ ↦ mul_self_nonneg _
  gradInner_continuous hu hv :=
    continuous_finset_sum _ fun k _ ↦
      (continuous_su2DerivR (hu.of_le (by norm_num)) k).mul
        (continuous_su2DerivR (hv.of_le (by norm_num)) k)
  gradInner_mul_left := fun {u v w} hu hv hw p ↦ by
    have hmul : ∀ k : Fin 3,
        su2DerivR k (fun q ↦ u q * v q) p = u p * su2DerivR k v p + v p * su2DerivR k u p := by
      intro k
      have hdu := hasDerivAt_su2DerivR_shift (hu.of_le (by norm_num)) k p 0
      have hdv := hasDerivAt_su2DerivR_shift (hv.of_le (by norm_num)) k p 0
      rw [su2ExpMap_zero, mul_one] at hdu hdv
      have hprod := hdu.fun_mul hdv
      simpa [su2DerivR, su2ExpMap_zero, mul_one, mul_comm, add_comm] using hprod.deriv
    simp_rw [hmul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  isSmoothC_re := fun {f} hf ↦ by
    refine (Complex.reCLM.contDiff.contDiffOn.comp hf (Set.mapsTo_univ _ _)).congr fun x hx ↦ ?_
    have hx' : x ≠ 0 := hx
    simp [su2ExtR, su2ExtC, hx']
  isSmoothC_im := fun {f} hf ↦ by
    refine (Complex.imCLM.contDiff.contDiffOn.comp hf (Set.mapsTo_univ _ _)).congr fun x hx ↦ ?_
    have hx' : x ≠ 0 := hx
    simp [su2ExtR, su2ExtC, hx']
  isSmoothR_of_local_comp₂ := fun {u} hloc ↦ by
    intro x0 hx0
    have hx0' : x0 ≠ 0 := hx0
    obtain ⟨U, hU_open, hp0_U, g₁, g₂, φ, S, hg₁, hg₂, hS_open, hφ, hmemS, heqU⟩ := hloc (projSU2 x0)
    have hproj_cont : ContinuousAt projSU2 x0 :=
      continuousOn_projSU2.continuousAt (isOpen_ne.mem_nhds hx0')
    have hnhds : ∀ᶠ x in nhds x0, x ≠ 0 ∧ projSU2 x ∈ U :=
      Filter.inter_mem (isOpen_ne.mem_nhds hx0') (hproj_cont.preimage_mem_nhds (hU_open.mem_nhds hp0_U))
    have hg1_at : ContDiffAt ℝ 2 (su2ExtR g₁) x0 := hg₁.contDiffAt (isOpen_ne.mem_nhds hx0')
    have hg2_at : ContDiffAt ℝ 2 (su2ExtR g₂) x0 := hg₂.contDiffAt (isOpen_ne.mem_nhds hx0')
    have hpair_at : ContDiffAt ℝ 2 (fun x : Vec4 ↦ (su2ExtR g₁ x, su2ExtR g₂ x)) x0 :=
      hg1_at.prodMk hg2_at
    have hmem0 : (su2ExtR g₁ x0, su2ExtR g₂ x0) ∈ S := by
      rw [su2ExtR_of_ne_zero g₁ hx0', su2ExtR_of_ne_zero g₂ hx0', ← projSU2_of_ne_zero hx0']
      exact hmemS (projSU2 x0) hp0_U
    have hcomp_at : ContDiffAt ℝ 2 (fun x : Vec4 ↦ φ (su2ExtR g₁ x, su2ExtR g₂ x)) x0 :=
      (hφ.contDiffAt (hS_open.mem_nhds hmem0)).comp x0 hpair_at
    refine (hcomp_at.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hnhds] with x ⟨hx_ne, hx_U⟩
    rw [su2ExtR_of_ne_zero u hx_ne, su2ExtR_of_ne_zero g₁ hx_ne, su2ExtR_of_ne_zero g₂ hx_ne,
      ← projSU2_of_ne_zero hx_ne]
    exact heqU (projSU2 x) hx_U
  laplacian_re_im := fun {f} hf p ↦ by
    have hre1 : ContDiffOn ℝ 1 (su2ExtR (fun q ↦ (f q).re)) {x : Vec4 | x ≠ 0} := by
      refine (Complex.reCLM.contDiff.contDiffOn.comp (hf.of_le (by norm_num)) (Set.mapsTo_univ _ _)).congr
        fun x hx ↦ ?_
      have hx' : x ≠ 0 := hx; simp [su2ExtR, su2ExtC, hx']
    have him1 : ContDiffOn ℝ 1 (su2ExtR (fun q ↦ (f q).im)) {x : Vec4 | x ≠ 0} := by
      refine (Complex.imCLM.contDiff.contDiffOn.comp (hf.of_le (by norm_num)) (Set.mapsTo_univ _ _)).congr
        fun x hx ↦ ?_
      have hx' : x ≠ 0 := hx; simp [su2ExtR, su2ExtC, hx']
    have h1st : ∀ (k : Fin 3) (q : SU2),
        su2DerivC k f q = (su2DerivR k (fun h ↦ (f h).re) q : ℂ) +
          Complex.I * (su2DerivR k (fun h ↦ (f h).im) q : ℂ) := by
      intro k q
      have hd := hasDerivAt_su2DerivC_shift (hf.of_le (by norm_num)) k q 0
      rw [su2ExpMap_zero, mul_one] at hd
      have hre_eq : su2DerivR k (fun h ↦ (f h).re) q = (su2DerivC k f q).re := by
        simpa [su2DerivR, Function.comp_def] using
          (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hd).deriv
      have him_eq : su2DerivR k (fun h ↦ (f h).im) q = (su2DerivC k f q).im := by
        simpa [su2DerivR, Function.comp_def] using
          (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hd).deriv
      rw [hre_eq, him_eq, mul_comm Complex.I, Complex.re_add_im]
    have h2nd : ∀ k : Fin 3,
        su2DerivC k (su2DerivC k f) p =
          (su2DerivR k (su2DerivR k (fun h ↦ (f h).re)) p : ℂ) +
          Complex.I * (su2DerivR k (su2DerivR k (fun h ↦ (f h).im)) p : ℂ) := by
      intro k
      have hd := hasDerivAt_su2DerivC_shift (contDiffOn_su2ExtC_su2DerivC hf k) k p 0
      rw [su2ExpMap_zero, mul_one] at hd
      have hdre := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hd).deriv
      have hdim := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hd).deriv
      have hre_fn : (fun s : ℝ ↦ (su2DerivC k f (p * su2ExpMap k s)).re) =
          fun s : ℝ ↦ su2DerivR k (fun h ↦ (f h).re) (p * su2ExpMap k s) := by
        ext s; rw [h1st k _]; simp
      have him_fn : (fun s : ℝ ↦ (su2DerivC k f (p * su2ExpMap k s)).im) =
          fun s : ℝ ↦ su2DerivR k (fun h ↦ (f h).im) (p * su2ExpMap k s) := by
        ext s; rw [h1st k _]; simp
      have hre_eq : su2DerivR k (su2DerivR k (fun h ↦ (f h).re)) p =
          (su2DerivC k (su2DerivC k f) p).re := by
        simpa [su2DerivR, Function.comp_def, hre_fn] using hdre
      have him_eq : su2DerivR k (su2DerivR k (fun h ↦ (f h).im)) p =
          (su2DerivC k (su2DerivC k f) p).im := by
        simpa [su2DerivR, Function.comp_def, him_fn] using hdim
      rw [hre_eq, him_eq, mul_comm Complex.I, Complex.re_add_im]
    simp_rw [h2nd, Finset.sum_add_distrib, ← Finset.mul_sum]
    push_cast; rfl
  laplacianR_mul := fun {u v} hu hv p ↦ by
    have h1st : ∀ (k : Fin 3) (q : SU2),
        su2DerivR k (fun h ↦ u h * v h) q = u q * su2DerivR k v q + v q * su2DerivR k u q := by
      intro k q
      have hdu := hasDerivAt_su2DerivR_shift (hu.of_le (by norm_num)) k q 0
      have hdv := hasDerivAt_su2DerivR_shift (hv.of_le (by norm_num)) k q 0
      rw [su2ExpMap_zero, mul_one] at hdu hdv
      simpa [su2DerivR, su2ExpMap_zero, mul_one, mul_comm, add_comm] using (hdu.fun_mul hdv).deriv
    have h2nd : ∀ k : Fin 3,
        su2DerivR k (su2DerivR k (fun h ↦ u h * v h)) p =
          u p * su2DerivR k (su2DerivR k v) p + v p * su2DerivR k (su2DerivR k u) p +
          2 * (su2DerivR k u p * su2DerivR k v p) := by
      intro k
      have hdu := hasDerivAt_su2DerivR_shift (hu.of_le (by norm_num)) k p 0
      have hdv := hasDerivAt_su2DerivR_shift (hv.of_le (by norm_num)) k p 0
      have hd2u := hasDerivAt_su2DerivR_shift (contDiffOn_su2ExtR_su2DerivR hu k) k p 0
      have hd2v := hasDerivAt_su2DerivR_shift (contDiffOn_su2ExtR_su2DerivR hv k) k p 0
      rw [su2ExpMap_zero, mul_one] at hdu hdv hd2u hd2v
      have htot := (hdu.fun_mul hd2v).fun_add (hdv.fun_mul hd2u)
      have heq : (fun s : ℝ ↦ su2DerivR k (fun h ↦ u h * v h) (p * su2ExpMap k s)) =
          fun s : ℝ ↦ u (p * su2ExpMap k s) * su2DerivR k v (p * su2ExpMap k s) +
            v (p * su2ExpMap k s) * su2DerivR k u (p * su2ExpMap k s) := by
        ext s; exact h1st k _
      rw [su2DerivR, heq, htot.deriv]
      simp only [su2ExpMap_zero, mul_one]; ring
    simp_rw [h2nd, Finset.sum_add_distrib, ← Finset.mul_sum]
  laplacianR_comp_cos := fun {α} hα p ↦ by
    have h1st : ∀ (k : Fin 3) (q : SU2),
        su2DerivR k (fun h ↦ Real.cos (α h)) q = -Real.sin (α q) * su2DerivR k α q := by
      intro k q
      have hdα := hasDerivAt_su2DerivR_shift (hα.of_le (by norm_num)) k q 0
      rw [su2ExpMap_zero, mul_one] at hdα
      simpa [su2DerivR, su2ExpMap_zero, mul_one] using hdα.cos.deriv
    have h2nd : ∀ k : Fin 3,
        su2DerivR k (su2DerivR k (fun h ↦ Real.cos (α h))) p =
          -Real.sin (α p) * su2DerivR k (su2DerivR k α) p -
          Real.cos (α p) * (su2DerivR k α p * su2DerivR k α p) := by
      intro k
      have hdα := hasDerivAt_su2DerivR_shift (hα.of_le (by norm_num)) k p 0
      have hd2α := hasDerivAt_su2DerivR_shift (contDiffOn_su2ExtR_su2DerivR hα k) k p 0
      rw [su2ExpMap_zero, mul_one] at hdα hd2α
      have htot := (hdα.sin.fun_neg).fun_mul hd2α
      have heq : (fun s : ℝ ↦ su2DerivR k (fun h ↦ Real.cos (α h)) (p * su2ExpMap k s)) =
          fun s : ℝ ↦ -Real.sin (α (p * su2ExpMap k s)) * su2DerivR k α (p * su2ExpMap k s) := by
        ext s; exact h1st k _
      rw [su2DerivR, heq, htot.deriv]
      simp only [su2ExpMap_zero, mul_one]; ring
    simp_rw [h2nd, Finset.sum_sub_distrib, ← Finset.mul_sum]
  laplacianR_comp_sin := fun {α} hα p ↦ by
    have h1st : ∀ (k : Fin 3) (q : SU2),
        su2DerivR k (fun h ↦ Real.sin (α h)) q = Real.cos (α q) * su2DerivR k α q := by
      intro k q
      have hdα := hasDerivAt_su2DerivR_shift (hα.of_le (by norm_num)) k q 0
      rw [su2ExpMap_zero, mul_one] at hdα
      simpa [su2DerivR, su2ExpMap_zero, mul_one] using hdα.sin.deriv
    have h2nd : ∀ k : Fin 3,
        su2DerivR k (su2DerivR k (fun h ↦ Real.sin (α h))) p =
          Real.cos (α p) * su2DerivR k (su2DerivR k α) p -
          Real.sin (α p) * (su2DerivR k α p * su2DerivR k α p) := by
      intro k
      have hdα := hasDerivAt_su2DerivR_shift (hα.of_le (by norm_num)) k p 0
      have hd2α := hasDerivAt_su2DerivR_shift (contDiffOn_su2ExtR_su2DerivR hα k) k p 0
      rw [su2ExpMap_zero, mul_one] at hdα hd2α
      have htot := hdα.cos.fun_mul hd2α
      have heq : (fun s : ℝ ↦ su2DerivR k (fun h ↦ Real.sin (α h)) (p * su2ExpMap k s)) =
          fun s : ℝ ↦ Real.cos (α (p * su2ExpMap k s)) * su2DerivR k α (p * su2ExpMap k s) := by
        ext s; exact h1st k _
      rw [su2DerivR, heq, htot.deriv]
      simp only [su2ExpMap_zero, mul_one]; ring
    simp_rw [h2nd, Finset.sum_sub_distrib, ← Finset.mul_sum]
  gradInner_comp_cos := fun {u α} _ hα p ↦ by
    have h1st : ∀ k : Fin 3,
        su2DerivR k (fun h ↦ Real.cos (α h)) p = -Real.sin (α p) * su2DerivR k α p := by
      intro k
      have hdα := hasDerivAt_su2DerivR_shift (hα.of_le (by norm_num)) k p 0
      rw [su2ExpMap_zero, mul_one] at hdα
      simpa [su2DerivR, su2ExpMap_zero, mul_one] using hdα.cos.deriv
    simp_rw [h1st]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  gradInner_comp_sin := fun {u α} _ hα p ↦ by
    have h1st : ∀ k : Fin 3,
        su2DerivR k (fun h ↦ Real.sin (α h)) p = Real.cos (α p) * su2DerivR k α p := by
      intro k
      have hdα := hasDerivAt_su2DerivR_shift (hα.of_le (by norm_num)) k p 0
      rw [su2ExpMap_zero, mul_one] at hdα
      simpa [su2DerivR, su2ExpMap_zero, mul_one] using hdα.sin.deriv
    simp_rw [h1st]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  integral_laplacian_eq_zero hf := by
    rw [integral_finset_sum]
    · exact Finset.sum_eq_zero fun k _ ↦
        integral_su2DerivC_eq_zero (contDiffOn_su2ExtC_su2DerivC hf k) k
    · intro k _
      exact (continuous_su2DerivC (contDiffOn_su2ExtC_su2DerivC hf k) k).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  div_mul_grad_integral_zero := fun {w α} hw hα ↦ by
    have hterm : ∀ (k : Fin 3) (h : SU2),
        w h * su2DerivR k (su2DerivR k α) h + su2DerivR k w h * su2DerivR k α h =
        su2DerivR k (fun q ↦ w q * su2DerivR k α q) h := by
      intro k h
      have hdw := hasDerivAt_su2DerivR_shift (hw.of_le (by norm_num)) k h 0
      have hd2α := hasDerivAt_su2DerivR_shift (contDiffOn_su2ExtR_su2DerivR hα k) k h 0
      rw [su2ExpMap_zero, mul_one] at hdw hd2α
      have hprod := hdw.fun_mul hd2α
      simpa [su2DerivR, su2ExpMap_zero, mul_one, add_comm] using hprod.deriv.symm
    have hsum_eq : (fun h : SU2 ↦ w h * (∑ k : Fin 3, su2DerivR k (su2DerivR k α) h) +
        ∑ k : Fin 3, su2DerivR k w h * su2DerivR k α h) =
        fun h : SU2 ↦ ∑ k : Fin 3, su2DerivR k (fun q ↦ w q * su2DerivR k α q) h := by
      ext h
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ hterm k h
    rw [hsum_eq, integral_finset_sum]
    · refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hprod_smooth : ContDiffOn ℝ 1 (su2ExtR (fun q ↦ w q * su2DerivR k α q)) {x : Vec4 | x ≠ 0} := by
        refine ((hw.of_le (by norm_num)).mul (contDiffOn_su2ExtR_su2DerivR hα k)).congr fun x hx ↦ ?_
        have hx' : x ≠ 0 := hx
        simp [su2ExtR, hx']
      exact integral_su2DerivR_eq_zero hprod_smooth k
    · intro k _
      have hprod_smooth : ContDiffOn ℝ 1 (su2ExtR (fun q ↦ w q * su2DerivR k α q)) {x : Vec4 | x ≠ 0} := by
        refine ((hw.of_le (by norm_num)).mul (contDiffOn_su2ExtR_su2DerivR hα k)).congr fun x hx ↦ ?_
        have hx' : x ≠ 0 := hx
        simp [su2ExtR, hx']
      exact (continuous_su2DerivR hprod_smooth k).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  const_of_gradNormSq_zero hα hgrad := su2_const_of_gradNormSq_zero hα hgrad

/-! ### 7. Concrete `SemisimpleCoverData SU2 SU2 2 su2FundRep` -/

lemma su2_matrix_coeff_smooth (ψ : EuclideanSpace ℂ (Fin 2)) :
    su2IsSmoothC (fun h : SU2 ↦ expectVal (su2FundRep.toFun h) ψ) := by
  have hnorm_inv : ContDiffOn ℝ 2 (fun x : Vec4 ↦ ‖x‖⁻¹) {x : Vec4 | x ≠ 0} :=
    (contDiffOn_id.norm ℝ fun _ hx ↦ hx).inv fun _ hx ↦ norm_ne_zero_iff.mpr hx
  have hcoord : ∀ i : Fin 4, ContDiffOn ℝ 2 (fun x : Vec4 ↦ (‖x‖⁻¹ • x) i) {x : Vec4 | x ≠ 0} := by
    intro i
    have hsmul : ContDiffOn ℝ 2 (fun x : Vec4 ↦ ‖x‖⁻¹ • x) {x : Vec4 | x ≠ 0} :=
      hnorm_inv.smul contDiffOn_id
    exact (EuclideanSpace.proj i).contDiff.contDiffOn.comp hsmul (Set.mapsTo_univ _ _)
  have hmat : ∀ r c : Fin 2, ContDiffOn ℝ 2 (fun x : Vec4 ↦ su2FundMat (‖x‖⁻¹ • x) r c)
      {x : Vec4 | x ≠ 0} := by
    intro r c
    have hc : ∀ i : Fin 4, ContDiffOn ℝ 2 (fun x : Vec4 ↦ ((‖x‖⁻¹ • x) i : ℂ)) {x : Vec4 | x ≠ 0} :=
      fun i ↦ Complex.ofRealCLM.contDiff.contDiffOn.comp (hcoord i) (Set.mapsTo_univ _ _)
    fin_cases r <;> fin_cases c <;>
      simp only [su2FundMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one]
    · exact (hc 0).add ((hc 3).mul contDiffOn_const)
    · exact (hc 2).sub ((hc 1).mul contDiffOn_const)
    · exact (hc 2).neg.sub ((hc 1).mul contDiffOn_const)
    · exact (hc 0).sub ((hc 3).mul contDiffOn_const)
  have hexp : ContDiffOn ℝ 2 (fun x : Vec4 ↦ expectVal (su2FundMat (‖x‖⁻¹ • x)) ψ) {x : Vec4 | x ≠ 0} := by
    unfold expectVal
    refine ContDiffOn.sum fun r _ ↦ ContDiffOn.sum fun c _ ↦ ?_
    exact (contDiffOn_const.mul (hmat r c)).mul contDiffOn_const
  refine hexp.congr fun x hx ↦ ?_
  rw [su2ExtC_of_ne_zero _ hx]
  rfl

lemma su2DerivC_expectVal_fundRep (ψ : EuclideanSpace ℂ (Fin 2)) (B : Matrix (Fin 2) (Fin 2) ℂ)
    (k : Fin 3) (h : SU2) :
    su2DerivC k (fun h' : SU2 ↦ expectVal (su2FundRep.toFun h' * B) ψ) h =
    expectVal (su2FundRep.toFun h * su2Gen k * B) ψ := by
  have hd := hasDerivAt_su2FundRep_expMap k
  have hd_entry : ∀ r c : Fin 2,
      HasDerivAt (fun t : ℝ ↦ su2FundRep.toFun (su2ExpMap k t) r c) (su2Gen k r c) 0 := by
    intro r c
    exact hasDerivAt_pi.mp (hasDerivAt_pi.mp hd r) c
  have hprod : ∀ r c : Fin 2,
      HasDerivAt (fun t : ℝ ↦ (su2FundRep.toFun (h * su2ExpMap k t) * B) r c)
        ((su2FundRep.toFun h * su2Gen k * B) r c) 0 := by
    intro r c
    have heq : (fun t : ℝ ↦ (su2FundRep.toFun (h * su2ExpMap k t) * B) r c) =
        fun t : ℝ ↦ ∑ a : Fin 2, ∑ b : Fin 2,
          su2FundRep.toFun h r a * su2FundRep.toFun (su2ExpMap k t) a b * B b c := by
      ext t
      rw [su2FundRep.map_mul']
      simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
    have heq_rhs : (su2FundRep.toFun h * su2Gen k * B) r c =
        ∑ a : Fin 2, ∑ b : Fin 2, su2FundRep.toFun h r a * su2Gen k a b * B b c := by
      simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [heq, heq_rhs]
    refine HasDerivAt.fun_sum fun a _ ↦ HasDerivAt.fun_sum fun b _ ↦ ?_
    exact ((hd_entry a b).const_mul (su2FundRep.toFun h r a)).mul_const (B b c)
  have htot : HasDerivAt (fun t : ℝ ↦ expectVal (su2FundRep.toFun (h * su2ExpMap k t) * B) ψ)
      (expectVal (su2FundRep.toFun h * su2Gen k * B) ψ) 0 := by
    unfold expectVal
    refine HasDerivAt.fun_sum fun r _ ↦ HasDerivAt.fun_sum fun c _ ↦ ?_
    exact ((hprod r c).const_mul (star (ψ r))).mul_const (ψ c)
  exact htot.deriv

/-- Concrete `SemisimpleCoverData` witnessing non-vacuity of Lemma 7.1 and Theorem 1.4
on `G = Gss = SU(2)` with the 2-dimensional fundamental spin-1/2 representation. -/
noncomputable def su2SemisimpleCover : SemisimpleCoverData SU2 SU2 2 su2FundRep where
  lap := su2Laplacian
  pi_irred := su2FundRep_irred
  p := MonoidHom.id SU2
  p_mem_commutator := su2_mem_commutator
  decomp_center_cover g := ⟨1, g, Subgroup.one_mem _, (one_mul g).symm⟩
  dimLie := 3
  expMap := su2ExpMap
  expMap_zero := su2ExpMap_zero
  gen := su2Gen
  hasDerivAt_piTilde_expMap := hasDerivAt_su2FundRep_expMap
  adMat := su2AdMat
  adMat_orth := su2AdMat_orth
  ad_conj := su2AdMat_conj
  matrix_coeff_smooth := su2_matrix_coeff_smooth
  expMap_add := su2ExpMap_add
  laplacian_eq_sum_secondDeriv := fun {f d2} hf hd2 h ↦ by
    change ∑ k : Fin 3, su2DerivC k (su2DerivC k f) h = ∑ k : Fin 3, d2 k h
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h1st : (fun t : ℝ ↦ deriv (fun s : ℝ ↦ f (h * su2ExpMap k s)) t) =
        fun t : ℝ ↦ su2DerivC k f (h * su2ExpMap k t) := by
      ext t
      exact (hasDerivAt_su2DerivC_shift (hf.of_le (by norm_num)) k h t).deriv
    have h2 := hd2 k h
    rw [h1st] at h2
    exact h2.deriv
  gen_zero_imp_trivial := su2Gen_zero_imp_trivial

end Hudson
