/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import ChallengeDefs
import Hudson.Basic

/-!
# Concrete `SU(2) ≅ S³` Group, Fundamental Representation, and Topology

This module constructs the concrete Lie group `SU2` as unit quaternions in `ℝ⁴`, and proves:
1. Its group structure, continuity, compactness, connectedness, local path-connectedness,
   and simple connectedness (`SimplyConnectedSpace SU2` via piecewise-chord homotopy avoiding
   a finite union of 2D planes in `ℝ⁴` followed by stereographic contraction).
2. Its irreducible 2-dimensional fundamental unitary representation `su2FundRep : UnitaryRep SU2 2`.
3. `[SU2, SU2] = SU2` (`su2_mem_commutator`), one-parameter subgroups `su2ExpMap`, generators
   `su2Gen k = -i J_k`, and orthogonal Adjoint matrices `su2AdMat : SU2 → SO(3)`.
-/

open scoped Matrix ComplexConjugate BigOperators unitInterval commutatorElement
open MeasureTheory

namespace Hudson

/-- Four-dimensional Euclidean space `ℝ⁴`. -/
abbrev Vec4 := EuclideanSpace ℝ (Fin 4)

/-- Helper constructor for `Vec4`. -/
noncomputable def mkVec4 (a b c d : ℝ) : Vec4 :=
  WithLp.toLp 2 (![a, b, c, d] : Fin 4 → ℝ)

lemma mkVec4_0 (a b c d : ℝ) : mkVec4 a b c d 0 = a := rfl
lemma mkVec4_1 (a b c d : ℝ) : mkVec4 a b c d 1 = b := rfl
lemma mkVec4_2 (a b c d : ℝ) : mkVec4 a b c d 2 = c := rfl
lemma mkVec4_3 (a b c d : ℝ) : mkVec4 a b c d 3 = d := rfl

lemma norm_sq_vec4 (v : Vec4) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]

/-- Concrete model of `SU(2)` as the unit 3-sphere `S³ ⊂ ℝ⁴` of unit quaternions. -/
abbrev SU2 := { q : Vec4 // ‖q‖ = 1 }

/-- Quaternion multiplication on `ℝ⁴`. -/
noncomputable def qmulVec (p q : Vec4) : Vec4 :=
  mkVec4
    (p 0 * q 0 - p 1 * q 1 - p 2 * q 2 - p 3 * q 3)
    (p 0 * q 1 + p 1 * q 0 + p 2 * q 3 - p 3 * q 2)
    (p 0 * q 2 - p 1 * q 3 + p 2 * q 0 + p 3 * q 1)
    (p 0 * q 3 + p 1 * q 2 - p 2 * q 1 + p 3 * q 0)

/-- Quaternion conjugation on `ℝ⁴`. -/
noncomputable def qconjVec (p : Vec4) : Vec4 :=
  mkVec4 (p 0) (-p 1) (-p 2) (-p 3)

lemma norm_sq_qmulVec (p q : Vec4) : ‖qmulVec p q‖ ^ 2 = ‖p‖ ^ 2 * ‖q‖ ^ 2 := by
  rw [norm_sq_vec4, norm_sq_vec4, norm_sq_vec4]
  simp only [qmulVec, mkVec4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  change (p 0 * q 0 - p 1 * q 1 - p 2 * q 2 - p 3 * q 3) ^ 2 +
      (p 0 * q 1 + p 1 * q 0 + p 2 * q 3 - p 3 * q 2) ^ 2 +
      (p 0 * q 2 - p 1 * q 3 + p 2 * q 0 + p 3 * q 1) ^ 2 +
      (p 0 * q 3 + p 1 * q 2 - p 2 * q 1 + p 3 * q 0) ^ 2 =
    (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2) * (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2)
  ring

lemma norm_qmulVec (p q : Vec4) : ‖qmulVec p q‖ = ‖p‖ * ‖q‖ := by
  have hsq := norm_sq_qmulVec p q
  have h1 : 0 ≤ ‖qmulVec p q‖ := norm_nonneg _
  have h2 : 0 ≤ ‖p‖ * ‖q‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  nlinarith

lemma norm_qconjVec (p : Vec4) : ‖qconjVec p‖ = ‖p‖ := by
  have hsq : ‖qconjVec p‖ ^ 2 = ‖p‖ ^ 2 := by
    rw [norm_sq_vec4, norm_sq_vec4]
    simp only [qconjVec, mkVec4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    change (p 0) ^ 2 + (-p 1) ^ 2 + (-p 2) ^ 2 + (-p 3) ^ 2 =
      p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2
    ring
  nlinarith [norm_nonneg (qconjVec p), norm_nonneg p]

noncomputable instance : Group SU2 where
  mul p q := ⟨qmulVec p.1 q.1, by rw [norm_qmulVec, p.2, q.2, mul_one]⟩
  one := ⟨mkVec4 1 0 0 0, by
    have hsq : ‖mkVec4 1 0 0 0‖ ^ 2 = 1 := by rw [norm_sq_vec4]; norm_num [mkVec4]
    nlinarith [norm_nonneg (mkVec4 1 0 0 0)]⟩
  inv p := ⟨qconjVec p.1, by rw [norm_qconjVec, p.2]⟩
  mul_assoc p q r := by
    apply Subtype.ext; ext i
    change (qmulVec (qmulVec p.1 q.1) r.1) i = (qmulVec p.1 (qmulVec q.1 r.1)) i
    fin_cases i <;>
      simp only [qmulVec, mkVec4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      ring_nf
  one_mul p := by
    apply Subtype.ext; ext i
    change (qmulVec (mkVec4 1 0 0 0) p.1) i = p.1 i
    fin_cases i <;> simp [qmulVec, mkVec4]
  mul_one p := by
    apply Subtype.ext; ext i
    change (qmulVec p.1 (mkVec4 1 0 0 0)) i = p.1 i
    fin_cases i <;> simp [qmulVec, mkVec4]
  inv_mul_cancel p := by
    have hp : p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 + p.1 3 ^ 2 = 1 := by
      have := norm_sq_vec4 p.1; rw [p.2, one_pow] at this; exact this.symm
    apply Subtype.ext; ext i; fin_cases i <;>
      simp only [qmulVec, qconjVec, mkVec4, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
    · change p.1 0 * p.1 0 - -p.1 1 * p.1 1 - -p.1 2 * p.1 2 - -p.1 3 * p.1 3 = 1; linarith
    · change p.1 0 * p.1 1 + -p.1 1 * p.1 0 + -p.1 2 * p.1 3 - -p.1 3 * p.1 2 = 0; ring
    · change p.1 0 * p.1 2 - -p.1 1 * p.1 3 + -p.1 2 * p.1 0 + -p.1 3 * p.1 1 = 0; ring
    · change p.1 0 * p.1 3 + -p.1 1 * p.1 2 - -p.1 2 * p.1 1 + -p.1 3 * p.1 0 = 0; ring

/-! ### 1. Topology of `SU2 ≅ S³`: Compact, Locally Path-Connected, Simply Connected -/

lemma su2_eq_sphere : ({ q : Vec4 | ‖q‖ = 1 } : Set Vec4) = Metric.sphere (0 : Vec4) 1 := by
  ext q; simp [Metric.mem_sphere, dist_zero_right]

instance : CompactSpace SU2 := by
  have hc : IsCompact ({ q : Vec4 | ‖q‖ = 1 } : Set Vec4) := by
    rw [su2_eq_sphere]; exact isCompact_sphere 0 1
  exact isCompact_iff_compactSpace.mp hc

/-- Radial normalization onto `SU2` for nonzero `v : Vec4`. -/
noncomputable def normalizeVec4 (v : Vec4) (hv : v ≠ 0) : SU2 :=
  ⟨‖v‖⁻¹ • v, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩

/-- If `‖p - q‖ < 2` on `SU2`, then `(1 - t) p + t q ≠ 0` for all `t ∈ I`. -/
lemma convex_comb_ne_zero_of_dist_lt_two {p q : SU2} (hdist : ‖p.1 - q.1‖ < 2) (t : I) :
    (1 - (t : ℝ)) • p.1 + (t : ℝ) • q.1 ≠ 0 := by
  intro h0
  have h1 : (1 - (t : ℝ)) • p.1 = -((t : ℝ) • q.1) := eq_neg_of_add_eq_zero_left h0
  have hn := congr_arg norm h1
  rw [norm_neg, norm_smul, norm_smul, p.2, q.2, mul_one, mul_one,
    Real.norm_of_nonneg (sub_nonneg.mpr t.2.2), Real.norm_of_nonneg t.2.1] at hn
  have ht : (t : ℝ) = 1 / 2 := by linarith
  rw [ht] at h0
  have hpq : p.1 + q.1 = 0 := by
    have : (1 / 2 : ℝ) • (p.1 + q.1) = 0 := by
      rw [smul_add]; convert h0 using 2 <;> norm_num
    exact (smul_eq_zero.mp this).resolve_left (by norm_num)
  have hq : q.1 = -p.1 := eq_neg_of_add_eq_zero_right hpq
  rw [hq, sub_neg_eq_add, ← two_smul ℝ, norm_smul, p.2] at hdist
  norm_num at hdist

instance : LocallyPathConnectedSpace SU2 := by
  refine ⟨fun p ↦ ?_⟩
  rw [Filter.hasBasis_iff]
  intro U
  constructor
  · intro hU
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hU
    let r' : ℝ := min r 1
    have hr'_pos : 0 < r' := lt_min hr_pos zero_lt_one
    have hball_path : ∀ x ∈ Metric.ball p r', JoinedIn (Metric.ball p r') p x := by
      intro x hx
      have hdist_lt1 : ‖p.1 - x.1‖ < 1 := by
        rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm, norm_sub_rev] at hx
        exact lt_of_lt_of_le hx (min_le_right r 1)
      have hne : ∀ t : I, (1 - (t : ℝ)) • p.1 + (t : ℝ) • x.1 ≠ 0 := fun t ↦
        convex_comb_ne_zero_of_dist_lt_two (by linarith) t
      let γ : Path p x :=
        { toFun := fun t ↦ normalizeVec4 ((1 - (t : ℝ)) • p.1 + (t : ℝ) • x.1) (hne t)
          continuous_toFun := by
            refine Continuous.subtype_mk ?_ _
            have hlin : Continuous (fun t : I ↦ (1 - (t : ℝ)) • p.1 + (t : ℝ) • x.1) :=
              ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
                (continuous_subtype_val.smul continuous_const)
            exact (hlin.norm.inv₀ (fun t ↦ norm_ne_zero_iff.mpr (hne t))).smul hlin
          source' := by apply Subtype.ext; simp [normalizeVec4, p.2]
          target' := by apply Subtype.ext; simp [normalizeVec4, x.2] }
      refine ⟨γ, fun t ↦ ?_⟩
      rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]
      set v : Vec4 := (1 - (t : ℝ)) • p.1 + (t : ℝ) • x.1
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr (hne t)
      have hinner : ‖x.1 - p.1‖ < r' := by
        rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] at hx; exact hx
      have hv_sq : ‖v‖ ^ 2 = (1 - (t : ℝ)) ^ 2 + (t : ℝ) ^ 2 +
          2 * (1 - (t : ℝ)) * (t : ℝ) * inner ℝ p.1 x.1 := by
        have h := norm_add_sq_real ((1 - (t : ℝ)) • p.1) ((t : ℝ) • x.1)
        rw [norm_smul, norm_smul, p.2, x.2, mul_one, mul_one,
          Real.norm_of_nonneg (sub_nonneg.mpr t.2.2), Real.norm_of_nonneg t.2.1,
          inner_smul_left, inner_smul_right] at h
        simp only [conj_trivial] at h
        linarith
      have hpx_sq : ‖x.1 - p.1‖ ^ 2 = 2 - 2 * inner ℝ p.1 x.1 := by
        have h := norm_sub_sq_real x.1 p.1
        rw [x.2, p.2, real_inner_comm] at h; linarith
      have hip_le1 : inner ℝ p.1 x.1 ≤ 1 := by
        have h := abs_real_inner_le_norm p.1 x.1
        rw [p.2, x.2, mul_one] at h; exact (abs_le.mp h).2
      have hip_ge : 1 / 2 < inner ℝ p.1 x.1 := by
        have hsq : ‖x.1 - p.1‖ ^ 2 < 1 := by
          rw [norm_sub_rev] at hdist_lt1; nlinarith [norm_nonneg (x.1 - p.1)]
        linarith
      have hv_le1 : ‖v‖ ≤ 1 := by
        have ht01 : 0 ≤ (1 - (t : ℝ)) * (t : ℝ) := mul_nonneg (sub_nonneg.mpr t.2.2) t.2.1
        have hsq : ‖v‖ ^ 2 ≤ 1 := by nlinarith [t.2.1, t.2.2, ht01]
        nlinarith [norm_nonneg v]
      have hvp : inner ℝ v p.1 = (1 - (t : ℝ)) + (t : ℝ) * inner ℝ p.1 x.1 := by
        dsimp [v]; rw [inner_add_left, inner_smul_left, inner_smul_left,
          real_inner_self_eq_norm_sq, p.2, real_inner_comm]
        simp
      have hnorm_ge : inner ℝ p.1 x.1 ≤ inner ℝ v p.1 / ‖v‖ := by
        rw [le_div_iff₀ hv_pos]
        have h1 : inner ℝ p.1 x.1 ≤ inner ℝ v p.1 := by rw [hvp]; nlinarith [t.2.1, t.2.2]
        nlinarith
      have hdist_sq : ‖(γ t).1 - p.1‖ ^ 2 ≤ ‖x.1 - p.1‖ ^ 2 := by
        have h := norm_sub_sq_real (γ t).1 p.1
        rw [(γ t).2, p.2] at h
        have hinner_γ : inner ℝ (γ t).1 p.1 = inner ℝ v p.1 / ‖v‖ := by
          change inner ℝ (‖v‖⁻¹ • v) p.1 = inner ℝ v p.1 / ‖v‖
          rw [inner_smul_left]; simp [div_eq_inv_mul]
        rw [hinner_γ] at h
        linarith
      have hdist_le : ‖(γ t).1 - p.1‖ ≤ ‖x.1 - p.1‖ := by
        nlinarith [norm_nonneg ((γ t).1 - p.1), norm_nonneg (x.1 - p.1)]
      exact lt_of_le_of_lt hdist_le hinner
    exact ⟨Metric.ball p r', ⟨Metric.ball_mem_nhds p hr'_pos, ⟨p, Metric.mem_ball_self hr'_pos, hball_path⟩⟩,
      (Metric.ball_subset_ball (min_le_left r 1)).trans hr_sub⟩
  · rintro ⟨s, ⟨hs, _⟩, hsub⟩
    exact Filter.mem_of_superset hs hsub

/-- Stereographic projection from `q0 ∈ S³` onto `q0⊥ ⊂ ℝ⁴`. -/
noncomputable def stereoVec4 (q0 : SU2) (x : Vec4) : Vec4 :=
  (1 / (1 - inner ℝ x q0.1)) • (x - (inner ℝ x q0.1) • q0.1)

/-- Inverse stereographic projection from `q0⊥ ⊂ ℝ⁴` onto `S³ \ {q0}`. -/
noncomputable def stereoInvVec4 (q0 : SU2) (w : Vec4) : Vec4 :=
  (1 / (‖w‖ ^ 2 + 1)) • ((2 : ℝ) • w + (‖w‖ ^ 2 - 1) • q0.1)

lemma inner_lt_one_of_ne_su2 {x q0 : SU2} (hne : x ≠ q0) : inner ℝ x.1 q0.1 < 1 := by
  have hsq : ‖x.1 - q0.1‖ ^ 2 = 2 - 2 * inner ℝ x.1 q0.1 := by
    have h := norm_sub_sq_real x.1 q0.1; rw [x.2, q0.2] at h; linarith
  have hpos : 0 < ‖x.1 - q0.1‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (fun h ↦ hne (Subtype.ext h))))
  linarith

lemma inner_stereoVec4_eq_zero (q0 : SU2) (x : Vec4) :
    inner ℝ (stereoVec4 q0 x) q0.1 = 0 := by
  unfold stereoVec4
  rw [inner_smul_left, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, q0.2]
  simp

lemma norm_stereoInvVec4 (q0 : SU2) {w : Vec4} (hw : inner ℝ w q0.1 = 0) :
    ‖stereoInvVec4 q0 w‖ = 1 := by
  have hpos : 0 < ‖w‖ ^ 2 + 1 := by positivity
  have hsq : ‖(2 : ℝ) • w + (‖w‖ ^ 2 - 1) • q0.1‖ ^ 2 = (‖w‖ ^ 2 + 1) ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, q0.2, mul_one,
      inner_smul_left, inner_smul_right, hw]
    simp only [Real.norm_eq_abs, sq_abs, mul_zero, conj_trivial]
    ring
  have hn : ‖(2 : ℝ) • w + (‖w‖ ^ 2 - 1) • q0.1‖ = ‖w‖ ^ 2 + 1 := by
    nlinarith [norm_nonneg ((2 : ℝ) • w + (‖w‖ ^ 2 - 1) • q0.1)]
  unfold stereoInvVec4
  rw [norm_smul, hn, Real.norm_of_nonneg (by positivity), one_div_mul_cancel hpos.ne']

lemma stereoInvVec4_stereoVec4 {q0 x : SU2} (hne : x ≠ q0) :
    stereoInvVec4 q0 (stereoVec4 q0 x.1) = x.1 := by
  set c : ℝ := inner ℝ x.1 q0.1
  have hc : c < 1 := inner_lt_one_of_ne_su2 hne
  have h1mc : 0 < 1 - c := by linarith
  have hw_sq : ‖stereoVec4 q0 x.1‖ ^ 2 = (1 + c) / (1 - c) := by
    unfold stereoVec4
    rw [norm_smul, mul_pow, Real.norm_of_nonneg (by positivity)]
    have hsub_sq : ‖x.1 - c • q0.1‖ ^ 2 = 1 - c ^ 2 := by
      rw [norm_sub_sq_real, x.2, norm_smul, q0.2, mul_one, inner_smul_right,
        Real.norm_eq_abs, sq_abs]
      simp only [conj_trivial, c]
      ring
    rw [hsub_sq]
    change (1 / (1 - c)) ^ 2 * (1 - c ^ 2) = (1 + c) / (1 - c)
    field_simp [h1mc.ne']
    ring
  unfold stereoInvVec4
  rw [hw_sq]
  unfold stereoVec4
  have hdenom : (1 + c) / (1 - c) + 1 = 2 / (1 - c) := by field_simp [h1mc.ne']; ring
  have hnum : (1 + c) / (1 - c) - 1 = 2 * c / (1 - c) := by field_simp [h1mc.ne']; ring
  rw [hdenom, hnum]
  have hc_def : inner ℝ x.1 q0.1 = c := rfl
  rw [hc_def]
  ext i
  simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
  field_simp [h1mc.ne']
  ring

/-- Any loop in `SU2` avoiding some point `q0 ∈ SU2` is homotopic to the constant loop via
straight-line contraction in stereographic coordinates. -/
lemma loop_homotopic_refl_of_avoids {p0 q0 : SU2} (γ : Path p0 p0)
    (havoid : ∀ t : I, γ t ≠ q0) :
    γ.Homotopic (Path.refl p0) := by
  let w : I × I → Vec4 := fun ⟨s, t⟩ ↦
    (1 - (s : ℝ)) • stereoVec4 q0 (γ t).1 + (s : ℝ) • stereoVec4 q0 p0.1
  have hw_orth : ∀ q : I × I, inner ℝ (w q) q0.1 = 0 := by
    intro ⟨s, t⟩
    dsimp [w]
    rw [inner_add_left, inner_smul_left, inner_smul_left, inner_stereoVec4_eq_zero,
      inner_stereoVec4_eq_zero]
    simp
  have hw_cont : Continuous w := by
    have hst : Continuous (fun t : I ↦ stereoVec4 q0 (γ t).1) := by
      unfold stereoVec4
      have hc : Continuous (fun t : I ↦ inner ℝ (γ t).1 q0.1) :=
        (continuous_subtype_val.comp γ.continuous).inner continuous_const
      refine (continuous_const.div (continuous_const.sub hc) (fun t ↦ ?_)).smul
        ((continuous_subtype_val.comp γ.continuous).sub (hc.smul continuous_const))
      exact (sub_pos.mpr (inner_lt_one_of_ne_su2 (havoid t))).ne'
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (hst.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).smul continuous_const)
  refine ⟨{
    toFun := fun q ↦ ⟨stereoInvVec4 q0 (w q), norm_stereoInvVec4 q0 (hw_orth q)⟩
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      unfold stereoInvVec4
      have hnorm : Continuous (fun q : I × I ↦ ‖w q‖ ^ 2) := hw_cont.norm.pow 2
      have h2 : Continuous (fun q : I × I ↦ (2 : ℝ) • w q + (‖w q‖ ^ 2 - 1) • q0.1) :=
        (hw_cont.const_smul (2 : ℝ)).add ((hnorm.sub continuous_const).smul continuous_const)
      exact (continuous_const.div (hnorm.add continuous_const)
        (fun q ↦ (by positivity : (0 : ℝ) < ‖w q‖ ^ 2 + 1).ne')).smul h2
    map_zero_left := fun t ↦ by
      apply Subtype.ext
      change stereoInvVec4 q0 ((1 - (0 : ℝ)) • stereoVec4 q0 (γ t).1 + (0 : ℝ) • stereoVec4 q0 p0.1) = (γ t).1
      simp only [sub_zero, one_smul, zero_smul, add_zero]
      exact stereoInvVec4_stereoVec4 (havoid t)
    map_one_left := fun t ↦ by
      apply Subtype.ext
      change stereoInvVec4 q0 ((1 - (1 : ℝ)) • stereoVec4 q0 (γ t).1 + (1 : ℝ) • stereoVec4 q0 p0.1) = p0.1
      simp only [sub_self, zero_smul, one_smul, zero_add]
      exact stereoInvVec4_stereoVec4 (by simpa [γ.source] using havoid 0)
    prop' := fun s t ht ↦ by
      apply Subtype.ext
      have hγt : γ t = p0 := by
        rcases ht with rfl | rfl
        · exact γ.source
        · exact γ.target
      change stereoInvVec4 q0 ((1 - (s : ℝ)) • stereoVec4 q0 (γ t).1 + (s : ℝ) • stereoVec4 q0 p0.1) = (γ t).1
      rw [hγt, ← add_smul, sub_add_cancel, one_smul]
      exact stereoInvVec4_stereoVec4 (by simpa [γ.source] using havoid 0) }⟩

instance : PathConnectedSpace SU2 := by
  refine ⟨⟨1⟩, fun p q ↦ ?_⟩
  by_cases hanti : p.1 = -q.1
  · -- Pick a midpoint orthogonal to `q` (since `dim ℝ⁴ = 4 > 1`).
    let m : SU2 := if q.1 0 = 0 then 1 else ⟨mkVec4 0 1 0 0, by
      have hsq : ‖mkVec4 0 1 0 0‖ ^ 2 = 1 := by rw [norm_sq_vec4]; norm_num [mkVec4]
      nlinarith [norm_nonneg (mkVec4 0 1 0 0)]⟩
    have hpm : ‖p.1 - m.1‖ < 2 := by
      have hne : p.1 ≠ -m.1 := by
        intro heq
        have hqm : q.1 = m.1 := by
          have : -q.1 = -m.1 := hanti.symm.trans heq
          exact neg_inj.mp this
        dsimp [m] at hqm
        split_ifs at hqm with hq0
        · have h0 := congr_arg (fun v : Vec4 ↦ v 0) hqm
          have h1 : (1 : SU2).1 0 = 1 := by change (mkVec4 1 0 0 0) 0 = 1; simp [mkVec4]
          rw [h1] at h0; linarith
        · have h0 := congr_arg (fun v : Vec4 ↦ v 0) hqm
          simp [mkVec4] at h0; exact hq0 h0
      have hsq : ‖p.1 - m.1‖ ^ 2 < 4 := by
        have h1 := norm_add_sq_real p.1 m.1
        have h2 := norm_sub_sq_real p.1 m.1
        have hpos : 0 < ‖p.1 + m.1‖ ^ 2 :=
          sq_pos_of_pos (norm_pos_iff.mpr (fun h ↦ hne (eq_neg_of_add_eq_zero_left h)))
        rw [p.2, m.2] at h1 h2
        linarith
      nlinarith [norm_nonneg (p.1 - m.1)]
    have hmq : ‖m.1 - q.1‖ < 2 := by
      have hne : m.1 ≠ -q.1 := by
        intro heq
        dsimp [m] at heq
        split_ifs at heq with hq0
        · have h0 := congr_arg (fun v : Vec4 ↦ v 0) heq
          have h1 : (1 : SU2).1 0 = 1 := by change (mkVec4 1 0 0 0) 0 = 1; simp [mkVec4]
          rw [h1] at h0; simp [hq0] at h0
        · have h0 := congr_arg (fun v : Vec4 ↦ v 0) heq
          simp [mkVec4] at h0; exact hq0 (by linarith)
      have hsq : ‖m.1 - q.1‖ ^ 2 < 4 := by
        have h1 := norm_add_sq_real m.1 q.1
        have h2 := norm_sub_sq_real m.1 q.1
        have hpos : 0 < ‖m.1 + q.1‖ ^ 2 :=
          sq_pos_of_pos (norm_pos_iff.mpr (fun h ↦ hne (eq_neg_of_add_eq_zero_left h)))
        rw [m.2, q.2] at h1 h2
        linarith
      nlinarith [norm_nonneg (m.1 - q.1)]
    have h1 : Joined p m := ⟨{
      toFun := fun t ↦ normalizeVec4 ((1 - (t : ℝ)) • p.1 + (t : ℝ) • m.1)
        (convex_comb_ne_zero_of_dist_lt_two hpm t)
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        have hlin : Continuous (fun t : I ↦ (1 - (t : ℝ)) • p.1 + (t : ℝ) • m.1) :=
          ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
            (continuous_subtype_val.smul continuous_const)
        exact (hlin.norm.inv₀ (fun t ↦ norm_ne_zero_iff.mpr (convex_comb_ne_zero_of_dist_lt_two hpm t))).smul hlin
      source' := by apply Subtype.ext; simp [normalizeVec4, p.2]
      target' := by apply Subtype.ext; simp [normalizeVec4, m.2] }⟩
    have h2 : Joined m q := ⟨{
      toFun := fun t ↦ normalizeVec4 ((1 - (t : ℝ)) • m.1 + (t : ℝ) • q.1)
        (convex_comb_ne_zero_of_dist_lt_two hmq t)
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        have hlin : Continuous (fun t : I ↦ (1 - (t : ℝ)) • m.1 + (t : ℝ) • q.1) :=
          ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
            (continuous_subtype_val.smul continuous_const)
        exact (hlin.norm.inv₀ (fun t ↦ norm_ne_zero_iff.mpr (convex_comb_ne_zero_of_dist_lt_two hmq t))).smul hlin
      source' := by apply Subtype.ext; simp [normalizeVec4, m.2]
      target' := by apply Subtype.ext; simp [normalizeVec4, q.2] }⟩
    exact h1.trans h2
  · have hpq : ‖p.1 - q.1‖ < 2 := by
      have hsq : ‖p.1 - q.1‖ ^ 2 < 4 := by
        have h1 := norm_add_sq_real p.1 q.1
        have h2 := norm_sub_sq_real p.1 q.1
        have hpos : 0 < ‖p.1 + q.1‖ ^ 2 :=
          sq_pos_of_pos (norm_pos_iff.mpr (fun h ↦ hanti (eq_neg_of_add_eq_zero_left h)))
        rw [p.2, q.2] at h1 h2
        linarith
      nlinarith [norm_nonneg (p.1 - q.1)]
    exact ⟨{
      toFun := fun t ↦ normalizeVec4 ((1 - (t : ℝ)) • p.1 + (t : ℝ) • q.1)
        (convex_comb_ne_zero_of_dist_lt_two hpq t)
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        have hlin : Continuous (fun t : I ↦ (1 - (t : ℝ)) • p.1 + (t : ℝ) • q.1) :=
          ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
            (continuous_subtype_val.smul continuous_const)
        exact (hlin.norm.inv₀ (fun t ↦ norm_ne_zero_iff.mpr (convex_comb_ne_zero_of_dist_lt_two hpq t))).smul hlin
      source' := by apply Subtype.ext; simp [normalizeVec4, p.2]
      target' := by apply Subtype.ext; simp [normalizeVec4, q.2] }⟩

instance : SimplyConnectedSpace SU2 := by
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨inferInstance, fun p0 γ ↦ ?_⟩
  have hunif : UniformContinuous (fun t : I ↦ (γ t).1) :=
    CompactSpace.uniformContinuous_of_continuous (continuous_subtype_val.comp γ.continuous)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp hunif (1 / 2) (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    rw [hN0, Nat.cast_zero] at hN
    linarith [div_pos zero_lt_one hδ_pos]
  have hN' : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hstep : 1 / (N : ℝ) < δ := by
    rw [div_lt_iff₀ hN']; have := (div_lt_iff₀ hδ_pos).mp hN; linarith
  -- Piecewise linear approximation `L : I → Vec4` interpolating `γ` at `k / N`.
  let pt (k : ℕ) : I :=
    ⟨min 1 ((k : ℝ) / (N : ℝ)), ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩⟩
  let L : I → Vec4 := fun t ↦
    let k := min (N - 1) (Nat.floor ((t : ℝ) * (N : ℝ)))
    let u := (t : ℝ) * (N : ℝ) - (k : ℝ)
    (1 - u) • (γ (pt k)).1 + u • (γ (pt (k + 1))).1
  have hL_cont : Continuous L := by
    -- Continuity on each closed subinterval `[k/N, (k+1)/N]`.
    have hpiece : ∀ (k : ℕ) (hk : k < N),
        ContinuousOn L (Set.Icc ⟨(k : ℝ) / (N : ℝ), ⟨by positivity, (div_le_one hN').mpr (by exact_mod_cast Nat.le_of_lt hk)⟩⟩
          ⟨((k + 1 : ℕ) : ℝ) / (N : ℝ), ⟨by positivity, (div_le_one hN').mpr (by exact_mod_cast hk)⟩⟩) := by
      intro k hk
      let f_k : I → Vec4 := fun t ↦
        (1 - ((t : ℝ) * (N : ℝ) - (k : ℝ))) • (γ (pt k)).1 +
        ((t : ℝ) * (N : ℝ) - (k : ℝ)) • (γ (pt (k + 1))).1
      have hf_cont : Continuous f_k :=
        ((continuous_const.sub ((continuous_subtype_val.mul continuous_const).sub continuous_const)).smul continuous_const).add
          (((continuous_subtype_val.mul continuous_const).sub continuous_const).smul continuous_const)
      refine hf_cont.continuousOn.congr fun t ht ↦ ?_
      have hlo : (k : ℝ) ≤ (t : ℝ) * (N : ℝ) := by
        have := ht.1; change (k : ℝ) / (N : ℝ) ≤ (t : ℝ) at this
        exact (div_le_iff₀ hN').mp this
      have hhi : (t : ℝ) * (N : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
        have := ht.2; change (t : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (N : ℝ) at this
        exact (le_div_iff₀ hN').mp this
      by_cases hlt : (t : ℝ) * (N : ℝ) < ((k + 1 : ℕ) : ℝ)
      · have hfl : Nat.floor ((t : ℝ) * (N : ℝ)) = k :=
          Nat.floor_eq_iff (mul_nonneg t.2.1 hN'.le) |>.mpr ⟨hlo, by simpa using hlt⟩
        have hmin : min (N - 1) (Nat.floor ((t : ℝ) * (N : ℝ))) = k := by rw [hfl]; omega
        simp only [L, f_k, hmin]
      · have heq : (t : ℝ) * (N : ℝ) = ((k + 1 : ℕ) : ℝ) := le_antisymm hhi (not_lt.mp hlt)
        have hfl : Nat.floor ((t : ℝ) * (N : ℝ)) = k + 1 := by rw [heq, Nat.floor_natCast]
        by_cases hk1 : k + 1 < N
        · have hmin : min (N - 1) (Nat.floor ((t : ℝ) * (N : ℝ))) = k + 1 := by rw [hfl]; omega
          dsimp only [L, f_k]
          rw [hmin, heq, Nat.cast_add, Nat.cast_one]
          have h1 : (k : ℝ) + 1 - ((k : ℝ) + 1) = 0 := by ring
          have h2 : (k : ℝ) + 1 - (k : ℝ) = 1 := by ring
          rw [h1, h2]; simp
        · have hmin : min (N - 1) (Nat.floor ((t : ℝ) * (N : ℝ))) = k := by rw [hfl]; omega
          simp only [L, f_k, hmin]
    -- Cover `I` by the `N` closed subintervals.
    have hind : ∀ m : ℕ, m ≤ N →
        ContinuousOn L {t : I | (t : ℝ) ≤ (m : ℝ) / (N : ℝ)} := by
      intro m
      induction m with
      | zero =>
        intro _
        have hsub : {t : I | (t : ℝ) ≤ ((0 : ℕ) : ℝ) / (N : ℝ)} = {0} := by
          ext t; simp only [Nat.cast_zero, zero_div, Set.mem_setOf_eq, Set.mem_singleton_iff]
          exact ⟨fun h ↦ Subtype.ext (le_antisymm h t.2.1), fun h ↦ by rw [h]; rfl⟩
        rw [hsub]; exact continuousOn_singleton L 0
      | succ m ih =>
        intro hm
        have hprev := ih (Nat.le_of_succ_le hm)
        have hseg := hpiece m (by omega)
        have hunion : {t : I | (t : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / (N : ℝ)} =
            {t : I | (t : ℝ) ≤ (m : ℝ) / (N : ℝ)} ∪
            Set.Icc ⟨(m : ℝ) / (N : ℝ), ⟨by positivity, (div_le_one hN').mpr (by exact_mod_cast (by omega : m ≤ N))⟩⟩
              ⟨((m + 1 : ℕ) : ℝ) / (N : ℝ), ⟨by positivity, (div_le_one hN').mpr (by exact_mod_cast hm)⟩⟩ := by
          ext t; simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_Icc]
          constructor
          · intro h; by_cases hle : (t : ℝ) ≤ (m : ℝ) / (N : ℝ)
            · exact Or.inl hle
            · exact Or.inr ⟨le_of_not_ge hle, h⟩
          · rintro (h | ⟨_, h⟩)
            · exact le_trans h (by gcongr; exact_mod_cast Nat.le_succ m)
            · exact h
        rw [hunion]
        refine ContinuousOn.union_of_isClosed hprev hseg ?_ isClosed_Icc
        exact isClosed_le continuous_subtype_val continuous_const
    have hall := hind N le_rfl
    have huniv : {t : I | (t : ℝ) ≤ (N : ℝ) / (N : ℝ)} = Set.univ := by
      ext t; simp [div_self hN'.ne', t.2.2]
    rw [huniv] at hall
    exact continuousOn_univ.mp hall
  -- Show `‖L t - (γ t).1‖ < 1` for all `t : I`.
  have hL_close : ∀ t : I, ‖L t - (γ t).1‖ < 1 := by
    intro t
    set k := min (N - 1) (Nat.floor ((t : ℝ) * (N : ℝ)))
    set u := (t : ℝ) * (N : ℝ) - (k : ℝ)
    have hu0 : 0 ≤ u := by
      have hk_le : k ≤ Nat.floor ((t : ℝ) * (N : ℝ)) := min_le_right _ _
      have h1 : (k : ℝ) ≤ (Nat.floor ((t : ℝ) * (N : ℝ)) : ℝ) := by exact_mod_cast hk_le
      have h2 := Nat.floor_le (mul_nonneg t.2.1 hN'.le)
      linarith
    have hu1 : u ≤ 1 := by
      by_cases hlt : Nat.floor ((t : ℝ) * (N : ℝ)) ≤ N - 1
      · have hk : k = Nat.floor ((t : ℝ) * (N : ℝ)) := min_eq_right hlt
        dsimp [u]; rw [hk]
        linarith [Nat.lt_floor_add_one ((t : ℝ) * (N : ℝ))]
      · have hk : k = N - 1 := min_eq_left (by omega)
        dsimp [u]; rw [hk]
        have h1 : (t : ℝ) * (N : ℝ) ≤ (N : ℝ) := by nlinarith [t.2.2]
        have h2 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub hN_pos, Nat.cast_one]
        linarith
    have hd1 : dist (pt k) t < δ := by
      rw [Subtype.dist_eq, Real.dist_eq]
      have hk_lt : (k : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN').mpr (by exact_mod_cast (by omega : k ≤ N))
      have hpt : (pt k : ℝ) = (k : ℝ) / (N : ℝ) := min_eq_right hk_lt
      rw [hpt, abs_lt]
      constructor
      · have : (t : ℝ) - (k : ℝ) / (N : ℝ) = u / (N : ℝ) := by dsimp [u]; field_simp [hN'.ne']
        have : u / (N : ℝ) ≤ 1 / (N : ℝ) := by gcongr
        linarith
      · have : (t : ℝ) - (k : ℝ) / (N : ℝ) = u / (N : ℝ) := by dsimp [u]; field_simp [hN'.ne']
        have : 0 ≤ u / (N : ℝ) := by positivity
        linarith
    have hd2 : dist (pt (k + 1)) t < δ := by
      rw [Subtype.dist_eq, Real.dist_eq]
      have hk_le : ((k + 1 : ℕ) : ℝ) / (N : ℝ) ≤ 1 :=
        (div_le_one hN').mpr (by exact_mod_cast (by omega : k + 1 ≤ N))
      have hpt : (pt (k + 1) : ℝ) = ((k + 1 : ℕ) : ℝ) / (N : ℝ) := min_eq_right hk_le
      rw [hpt, abs_lt]
      have hdiff : ((k + 1 : ℕ) : ℝ) / (N : ℝ) - (t : ℝ) = (1 - u) / (N : ℝ) := by
        change ((k + 1 : ℕ) : ℝ) / (N : ℝ) - (t : ℝ) = (1 - ((t : ℝ) * (N : ℝ) - (k : ℝ))) / (N : ℝ)
        rw [Nat.cast_add, Nat.cast_one]; field_simp [hN'.ne']; ring
      rw [hdiff]
      constructor
      · have : 0 ≤ (1 - u) / (N : ℝ) := by positivity
        linarith
      · have : (1 - u) / (N : ℝ) ≤ 1 / (N : ℝ) := by gcongr; linarith
        linarith
    have hn1 : ‖(γ (pt k)).1 - (γ t).1‖ < 1 / 2 := by simpa [dist_eq_norm] using hδ hd1
    have hn2 : ‖(γ (pt (k + 1))).1 - (γ t).1‖ < 1 / 2 := by simpa [dist_eq_norm] using hδ hd2
    have hrew : L t - (γ t).1 =
        (1 - u) • ((γ (pt k)).1 - (γ t).1) + u • ((γ (pt (k + 1))).1 - (γ t).1) := by
      have hLt : L t = (1 - u) • (γ (pt k)).1 + u • (γ (pt (k + 1))).1 := rfl
      rw [hLt]; simp only [smul_sub]; module
    rw [hrew]
    calc ‖(1 - u) • ((γ (pt k)).1 - (γ t).1) + u • ((γ (pt (k + 1))).1 - (γ t).1)‖
        ≤ ‖(1 - u) • ((γ (pt k)).1 - (γ t).1)‖ + ‖u • ((γ (pt (k + 1))).1 - (γ t).1)‖ :=
          norm_add_le _ _
      _ = (1 - u) * ‖(γ (pt k)).1 - (γ t).1‖ + u * ‖(γ (pt (k + 1))).1 - (γ t).1‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hu0]
      _ ≤ (1 - u) * (1 / 2) + u * (1 / 2) := by nlinarith
      _ < 1 := by linarith
  have hhom_ne : ∀ (s t : I), (1 - (s : ℝ)) • (γ t).1 + (s : ℝ) • L t ≠ 0 := by
    intro s t h0
    have hdiff : (1 - (s : ℝ)) • (γ t).1 + (s : ℝ) • L t - (γ t).1 = (s : ℝ) • (L t - (γ t).1) := by
      simp only [smul_sub, sub_smul, one_smul]; abel
    have hnorm_lt : ‖(1 - (s : ℝ)) • (γ t).1 + (s : ℝ) • L t - (γ t).1‖ < 1 := by
      rw [hdiff, norm_smul, Real.norm_of_nonneg s.2.1]
      have hs1 : (s : ℝ) ≤ 1 := s.2.2
      have hlt1 : ‖L t - (γ t).1‖ < 1 := hL_close t
      have hnn : 0 ≤ ‖L t - (γ t).1‖ := norm_nonneg _
      nlinarith
    rw [h0, zero_sub, norm_neg, (γ t).2] at hnorm_lt
    linarith
  have hL0 : L 0 = p0.1 := by
    dsimp [L]
    have h0 : min (N - 1) (Nat.floor ((0 : ℝ) * (N : ℝ))) = 0 := by simp
    simp only [Set.Icc.coe_zero, zero_mul, Nat.floor_zero, Nat.min_zero, Nat.cast_zero, sub_self,
      sub_zero, one_smul, zero_smul, add_zero]
    have hpt0 : pt 0 = 0 := by ext; simp [pt]
    rw [hpt0, γ.source]
  have hL1 : L 1 = p0.1 := by
    dsimp [L]
    have h1 : min (N - 1) (Nat.floor ((1 : ℝ) * (N : ℝ))) = N - 1 := by
      rw [one_mul, Nat.floor_natCast]; omega
    simp only [Set.Icc.coe_one, one_mul, Nat.floor_natCast]
    have hmin : min (N - 1) N = N - 1 := Nat.min_eq_left (Nat.sub_le N 1)
    rw [hmin]
    have hu : (N : ℝ) - ((N - 1 : ℕ) : ℝ) = 1 := by rw [Nat.cast_sub hN_pos, Nat.cast_one]; ring
    rw [hu, sub_self, zero_smul, one_smul, zero_add]
    have hptN : pt (N - 1 + 1) = 1 := by
      ext; dsimp [pt]; rw [Nat.sub_add_cancel hN_pos, div_self hN'.ne', min_self]
    rw [hptN, γ.target]
  let γtilde : Path p0 p0 :=
    { toFun := fun t ↦ normalizeVec4 (L t) (by simpa using hhom_ne 1 t)
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact (hL_cont.norm.inv₀ (fun t ↦ norm_ne_zero_iff.mpr (by simpa using hhom_ne 1 t))).smul hL_cont
      source' := by apply Subtype.ext; simp [normalizeVec4, hL0, p0.2]
      target' := by apply Subtype.ext; simp [normalizeVec4, hL1, p0.2] }
  have hhom1 : γ.Homotopic γtilde := ⟨{
    toFun := fun ⟨s, t⟩ ↦ normalizeVec4 ((1 - (s : ℝ)) • (γ t).1 + (s : ℝ) • L t) (hhom_ne s t)
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      have hlin : Continuous (fun q : I × I ↦ (1 - (q.1 : ℝ)) • (γ q.2).1 + (q.1 : ℝ) • L q.2) :=
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
          (continuous_subtype_val.comp (γ.continuous.comp continuous_snd))).add
        ((continuous_subtype_val.comp continuous_fst).smul (hL_cont.comp continuous_snd))
      exact (hlin.norm.inv₀ (fun q ↦ norm_ne_zero_iff.mpr (hhom_ne q.1 q.2))).smul hlin
    map_zero_left := fun t ↦ by apply Subtype.ext; simp [normalizeVec4, (γ t).2]
    map_one_left := fun t ↦ by apply Subtype.ext; simp [normalizeVec4, γtilde]
    prop' := fun s t ht ↦ by
      apply Subtype.ext
      rcases ht with rfl | rfl
      · simp [normalizeVec4, γ.source, hL0, ← add_smul, p0.2]
      · simp [normalizeVec4, γ.target, hL1, ← add_smul, p0.2] }⟩
  -- Pick `q0 ∈ SU2` outside the finite union of `N` 2-dimensional planes containing `γtilde`.
  let P (k : Fin N) : Submodule ℝ Vec4 :=
    Submodule.span ℝ ({(γ (pt k.val)).1, (γ (pt (k.val + 1))).1} : Set Vec4)
  have hP_ne_top : ∀ k : Fin N, P k ≠ ⊤ := by
    intro k htop
    have hfin : Module.finrank ℝ (P k) ≤ 2 := by
      calc Module.finrank ℝ (P k)
          ≤ ({(γ (pt k.val)).1, (γ (pt (k.val + 1))).1} : Finset Vec4).card := by
            simpa [P] using finrank_span_le_card ({(γ (pt k.val)).1, (γ (pt (k.val + 1))).1} : Set Vec4)
        _ ≤ 2 := Finset.card_le_two
    rw [htop, finrank_top, finrank_euclideanSpace_fin] at hfin
    omega
  have hunion_null : volume (⋃ k : Fin N, (P k : Set Vec4)) = 0 :=
    measure_iUnion_null fun k ↦ Measure.addHaar_submodule volume (P k) (hP_ne_top k)
  have hball_pos : 0 < volume (Metric.ball (0 : Vec4) 1) :=
    Metric.measure_ball_pos volume 0 zero_lt_one
  have hex_v : ∃ v : Vec4, v ∉ ⋃ k : Fin N, (P k : Set Vec4) := by
    by_contra hall
    push Not at hall
    have huniv : (⋃ k : Fin N, (P k : Set Vec4)) = Set.univ := Set.eq_univ_of_forall hall
    have hle : volume (Metric.ball (0 : Vec4) 1) ≤ volume (⋃ k : Fin N, (P k : Set Vec4)) :=
      measure_mono (by rw [huniv]; exact Set.subset_univ _)
    rw [hunion_null] at hle
    exact not_lt_of_ge hle hball_pos
  obtain ⟨v, hv_not⟩ := hex_v
  have hv_ne : v ≠ 0 := by
    intro hv0; subst hv0
    exact hv_not (Set.mem_iUnion.mpr ⟨⟨0, hN_pos⟩, (P ⟨0, hN_pos⟩).zero_mem⟩)
  let q0 : SU2 := normalizeVec4 v hv_ne
  have havoid : ∀ t : I, γtilde t ≠ q0 := by
    intro t heq
    set k := min (N - 1) (Nat.floor ((t : ℝ) * (N : ℝ)))
    have hk_lt : k < N := by omega
    have hLt_mem : L t ∈ P ⟨k, hk_lt⟩ := by
      dsimp [L, P]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    have hq0_mem : q0.1 ∈ P ⟨k, hk_lt⟩ := by
      rw [← congr_arg Subtype.val heq]
      exact Submodule.smul_mem _ _ hLt_mem
    have hv_mem : v ∈ P ⟨k, hk_lt⟩ := by
      have : v = ‖v‖ • q0.1 := by
        dsimp [q0, normalizeVec4]
        rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv_ne), one_smul]
      rw [this]; exact Submodule.smul_mem _ _ hq0_mem
    exact hv_not (Set.mem_iUnion.mpr ⟨⟨k, hk_lt⟩, hv_mem⟩)
  exact hhom1.trans (loop_homotopic_refl_of_avoids γtilde havoid)

/-! ### 2. Fundamental 2D Unitary Representation, Commutator, and Adjoint Action -/

/-- Fundamental `2 × 2` matrix of a quaternion `q = (q₀, q₁, q₂, q₃)`. -/
def su2FundMat (q : Vec4) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![(q 0 : ℂ) + (q 3 : ℂ) * Complex.I, (q 2 : ℂ) - (q 1 : ℂ) * Complex.I],
              ![-(q 2 : ℂ) - (q 1 : ℂ) * Complex.I, (q 0 : ℂ) - (q 3 : ℂ) * Complex.I]]

/-- Fundamental `2`-dimensional unitary representation `su2FundRep : SU2 → U(ℂ²)`. -/
noncomputable def su2FundRep : UnitaryRep SU2 2 where
  toFun q := su2FundMat q.1
  map_one' := by
    have h1 : (1 : SU2).1 = mkVec4 1 0 0 0 := rfl
    rw [h1]
    ext r c; fin_cases r <;> fin_cases c <;> simp [su2FundMat, mkVec4]
  map_mul' p q := by
    have hmul : (p * q).1 = qmulVec p.1 q.1 := rfl
    rw [hmul]
    ext r c; fin_cases r <;> fin_cases c <;>
    · simp only [su2FundMat, qmulVec, mkVec4, Matrix.mul_apply, Matrix.of_apply,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.tail_cons, Fin.zero_eta, Fin.mk_one]
      push_cast
      ring_nf; simp only [Complex.I_sq]; ring
  unitary' q := by
    have hq : q.1 0 ^ 2 + q.1 1 ^ 2 + q.1 2 ^ 2 + q.1 3 ^ 2 = 1 := by
      have := norm_sq_vec4 q.1; rw [q.2, one_pow] at this; exact this.symm
    have hqC : (q.1 0 : ℂ) ^ 2 + (q.1 1 : ℂ) ^ 2 + (q.1 2 : ℂ) ^ 2 + (q.1 3 : ℂ) ^ 2 = 1 := by
      have := congr_arg ((↑) : ℝ → ℂ) hq
      simpa only [Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_one] using this
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    constructor <;>
    · ext r c; fin_cases r <;> fin_cases c <;>
      · simp only [su2FundMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
          Matrix.of_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.isValue,
          Fin.reduceEq, ↓reduceIte, Complex.star_def,
          map_add, map_sub, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
        first
        | linear_combination hqC - ((q.1 3 : ℂ) ^ 2 + (q.1 1 : ℂ) ^ 2) * hI
        | ring

/-- `su2FundRep` is irreducible on `ℂ²`. -/
theorem su2FundRep_irred : IsIrreducibleRep su2FundRep := by
  intro S hS
  by_cases hbot : S = ⊥
  · exact Or.inl hbot
  · right
    rw [Submodule.eq_top_iff']
    obtain ⟨v, hvS, hv0⟩ : ∃ v ∈ S, v ≠ 0 := by
      by_contra h; push Not at h
      exact hbot ((Submodule.eq_bot_iff S).mpr h)
    let qz : SU2 := ⟨mkVec4 0 0 0 1, by
      have hsq : ‖mkVec4 0 0 0 1‖ ^ 2 = 1 := by rw [norm_sq_vec4]; norm_num [mkVec4]
      nlinarith [norm_nonneg (mkVec4 0 0 0 1)]⟩
    let qy : SU2 := ⟨mkVec4 0 0 1 0, by
      have hsq : ‖mkVec4 0 0 1 0‖ ^ 2 = 1 := by rw [norm_sq_vec4]; norm_num [mkVec4]
      nlinarith [norm_nonneg (mkVec4 0 0 1 0)]⟩
    have hvz : matMulVec (su2FundRep.toFun qz) v ∈ S := hS qz v hvS
    have h0_mem : WithLp.toLp 2 (![v 0, 0] : Fin 2 → ℂ) ∈ S := by
      have h : (1 / 2 : ℂ) • v + (-Complex.I / 2) • matMulVec (su2FundRep.toFun qz) v =
          WithLp.toLp 2 (![v 0, 0] : Fin 2 → ℂ) := by
        ext r; fin_cases r <;>
          simp [matMulVec, su2FundRep, su2FundMat, qz, mkVec4, Fin.sum_univ_two] <;>
          ring_nf <;> simp [Complex.I_sq] <;> ring
      rw [← h]; exact S.add_mem (S.smul_mem _ hvS) (S.smul_mem _ hvz)
    have h1_mem : WithLp.toLp 2 (![0, v 1] : Fin 2 → ℂ) ∈ S := by
      have h : (1 / 2 : ℂ) • v + (Complex.I / 2) • matMulVec (su2FundRep.toFun qz) v =
          WithLp.toLp 2 (![0, v 1] : Fin 2 → ℂ) := by
        ext r; fin_cases r <;>
          simp [matMulVec, su2FundRep, su2FundMat, qz, mkVec4, Fin.sum_univ_two] <;>
          ring_nf <;> simp [Complex.I_sq] <;> ring
      rw [← h]; exact S.add_mem (S.smul_mem _ hvS) (S.smul_mem _ hvz)
    have he01 : WithLp.toLp 2 (![(1 : ℂ), 0] : Fin 2 → ℂ) ∈ S ∧
        WithLp.toLp 2 (![(0 : ℂ), 1] : Fin 2 → ℂ) ∈ S := by
      by_cases hv00 : v 0 ≠ 0
      · have he0 : WithLp.toLp 2 (![(1 : ℂ), 0] : Fin 2 → ℂ) ∈ S := by
          have h : (v 0)⁻¹ • WithLp.toLp 2 (![v 0, 0] : Fin 2 → ℂ) =
              WithLp.toLp 2 (![(1 : ℂ), 0] : Fin 2 → ℂ) := by
            ext r; fin_cases r <;> simp [inv_mul_cancel₀ hv00]
          rw [← h]; exact S.smul_mem _ h0_mem
        have he1 : WithLp.toLp 2 (![(0 : ℂ), 1] : Fin 2 → ℂ) ∈ S := by
          have hy := hS qy _ he0
          have h : (-1 : ℂ) • matMulVec (su2FundRep.toFun qy) (WithLp.toLp 2 (![(1 : ℂ), 0] : Fin 2 → ℂ)) =
              WithLp.toLp 2 (![(0 : ℂ), 1] : Fin 2 → ℂ) := by
            ext r; fin_cases r <;>
              simp [matMulVec, su2FundRep, su2FundMat, qy, mkVec4, Fin.sum_univ_two]
          rw [← h]; exact S.smul_mem _ hy
        exact ⟨he0, he1⟩
      · have hv10 : v 1 ≠ 0 := by
          intro hv1
          apply hv0; ext r; fin_cases r
          · exact not_not.mp hv00
          · exact hv1
        have he1 : WithLp.toLp 2 (![(0 : ℂ), 1] : Fin 2 → ℂ) ∈ S := by
          have h : (v 1)⁻¹ • WithLp.toLp 2 (![0, v 1] : Fin 2 → ℂ) =
              WithLp.toLp 2 (![(0 : ℂ), 1] : Fin 2 → ℂ) := by
            ext r; fin_cases r <;> simp [inv_mul_cancel₀ hv10]
          rw [← h]; exact S.smul_mem _ h1_mem
        have he0 : WithLp.toLp 2 (![(1 : ℂ), 0] : Fin 2 → ℂ) ∈ S := by
          have hy := hS qy _ he1
          have h : matMulVec (su2FundRep.toFun qy) (WithLp.toLp 2 (![(0 : ℂ), 1] : Fin 2 → ℂ)) =
              WithLp.toLp 2 (![(1 : ℂ), 0] : Fin 2 → ℂ) := by
            ext r; fin_cases r <;>
              simp [matMulVec, su2FundRep, su2FundMat, qy, mkVec4, Fin.sum_univ_two]
          rw [← h]; exact hy
        exact ⟨he0, he1⟩
    intro x
    have hx : x = x 0 • WithLp.toLp 2 (![(1 : ℂ), 0] : Fin 2 → ℂ) +
        x 1 • WithLp.toLp 2 (![(0 : ℂ), 1] : Fin 2 → ℂ) := by
      ext r; fin_cases r <;> simp
    rw [hx]
    exact S.add_mem (S.smul_mem _ he01.1) (S.smul_mem _ he01.2)

/-- Every element of `SU2` is a commutator `u * v * u⁻¹ * v⁻¹`, hence `[SU2, SU2] = SU2`. -/
theorem su2_mem_commutator (h : SU2) : h ∈ commutator SU2 := by
  have hh : h.1 0 ^ 2 + h.1 1 ^ 2 + h.1 2 ^ 2 + h.1 3 ^ 2 = 1 := by
    have := norm_sq_vec4 h.1; rw [h.2, one_pow] at this; exact this.symm
  have ha_ge : -1 ≤ h.1 0 := by nlinarith
  have ha_le : h.1 0 ≤ 1 := by nlinarith
  set θ : ℝ := Real.arccos (h.1 0)
  have hcosθ : Real.cos θ = h.1 0 := Real.cos_arccos ha_ge ha_le
  have hsinθ : Real.sin θ = Real.sqrt (1 - h.1 0 ^ 2) := Real.sin_arccos (h.1 0)
  have him_sq : h.1 1 ^ 2 + h.1 2 ^ 2 + h.1 3 ^ 2 = 1 - h.1 0 ^ 2 := by linarith
  -- Choose unit imaginary direction `n = (nx, ny, nz)` with `h = cos θ + sin θ · n`,
  -- and unit imaginary `m = (mx, my, mz)` orthogonal to `n`.
  have hex_nm : ∃ (nx ny nz mx my mz : ℝ),
      nx ^ 2 + ny ^ 2 + nz ^ 2 = 1 ∧ mx ^ 2 + my ^ 2 + mz ^ 2 = 1 ∧
      nx * mx + ny * my + nz * mz = 0 ∧
      Real.sin θ * nx = h.1 1 ∧ Real.sin θ * ny = h.1 2 ∧ Real.sin θ * nz = h.1 3 := by
    by_cases hsin0 : Real.sin θ = 0
    · have h1m : 1 - h.1 0 ^ 2 = 0 := by
        have := congr_arg (fun x : ℝ ↦ x ^ 2) hsinθ
        rw [hsin0, zero_pow two_ne_zero, Real.sq_sqrt (by nlinarith)] at this
        exact this.symm
      have h1 : h.1 1 = 0 := by nlinarith
      have h2 : h.1 2 = 0 := by nlinarith
      have h3 : h.1 3 = 0 := by nlinarith
      exact ⟨1, 0, 0, 0, 1, 0, by norm_num, by norm_num, by norm_num,
        by simp [hsin0, h1], by simp [hsin0, h2], by simp [hsin0, h3]⟩
    · have hsin_sq : Real.sin θ ^ 2 = 1 - h.1 0 ^ 2 := by
        rw [hsinθ, Real.sq_sqrt (by nlinarith)]
      set nx := h.1 1 / Real.sin θ
      set ny := h.1 2 / Real.sin θ
      set nz := h.1 3 / Real.sin θ
      have hn : nx ^ 2 + ny ^ 2 + nz ^ 2 = 1 := by
        dsimp [nx, ny, nz]; field_simp [hsin0]; linarith
      by_cases hxy : nx ^ 2 + ny ^ 2 = 0
      · have hx0 : nx = 0 := by nlinarith
        have hy0 : ny = 0 := by nlinarith
        exact ⟨nx, ny, nz, 1, 0, 0, hn, by norm_num, by rw [hx0, hy0]; ring,
          mul_div_cancel₀ _ hsin0, mul_div_cancel₀ _ hsin0, mul_div_cancel₀ _ hsin0⟩
      · have hxy_pos : 0 < nx ^ 2 + ny ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hxy)
        set r := Real.sqrt (nx ^ 2 + ny ^ 2)
        have hr_pos : 0 < r := Real.sqrt_pos.mpr hxy_pos
        have hr_sq : r ^ 2 = nx ^ 2 + ny ^ 2 := Real.sq_sqrt hxy_pos.le
        refine ⟨nx, ny, nz, -ny / r, nx / r, 0, hn, ?_, ?_,
          mul_div_cancel₀ _ hsin0, mul_div_cancel₀ _ hsin0, mul_div_cancel₀ _ hsin0⟩
        · field_simp [hr_pos.ne']; linarith
        · field_simp [hr_pos.ne']; ring
  obtain ⟨nx, ny, nz, mx, my, mz, hn, hm, hnm, hx, hy, hz⟩ := hex_nm
  let u : SU2 := ⟨mkVec4 (Real.cos (θ / 2)) (Real.sin (θ / 2) * nx)
      (Real.sin (θ / 2) * ny) (Real.sin (θ / 2) * nz), by
    have hsq : ‖mkVec4 (Real.cos (θ / 2)) (Real.sin (θ / 2) * nx)
        (Real.sin (θ / 2) * ny) (Real.sin (θ / 2) * nz)‖ ^ 2 = 1 := by
      rw [norm_sq_vec4]; simp only [mkVec4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      change Real.cos (θ / 2) ^ 2 + (Real.sin (θ / 2) * nx) ^ 2 +
        (Real.sin (θ / 2) * ny) ^ 2 + (Real.sin (θ / 2) * nz) ^ 2 = 1
      linear_combination Real.sin (θ / 2) ^ 2 * hn + Real.cos_sq_add_sin_sq (θ / 2)
    nlinarith [norm_nonneg (mkVec4 (Real.cos (θ / 2)) (Real.sin (θ / 2) * nx)
      (Real.sin (θ / 2) * ny) (Real.sin (θ / 2) * nz))]⟩
  let v : SU2 := ⟨mkVec4 0 mx my mz, by
    have hsq : ‖mkVec4 0 mx my mz‖ ^ 2 = 1 := by
      rw [norm_sq_vec4]; simp only [mkVec4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      change 0 ^ 2 + mx ^ 2 + my ^ 2 + mz ^ 2 = 1; linarith
    nlinarith [norm_nonneg (mkVec4 0 mx my mz)]⟩
  have hcomm_eq : ⁅u, v⁆ = h := by
    have hcos2 : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
      have h2 := Real.cos_two_mul' (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h2; exact h2
    have hsin2 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      have h2 := Real.sin_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h2; exact h2
    rw [commutatorElement_def]
    have hmul_val : ∀ p q : SU2, (p * q).1 = qmulVec p.1 q.1 := fun _ _ ↦ rfl
    have hinv_val : ∀ p : SU2, (p⁻¹).1 = qconjVec p.1 := fun _ ↦ rfl
    apply Subtype.ext
    rw [hmul_val, hmul_val, hmul_val, hinv_val, hinv_val]
    ext i; fin_cases i <;>
      simp [qmulVec, qconjVec, mkVec4, u, v]
    · change _ = h.1 0
      rw [← hcosθ, hcos2]
      linear_combination
        (Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 * (nx ^ 2 + ny ^ 2 + nz ^ 2)) * hm -
        Real.sin (θ / 2) ^ 2 * hn +
        2 * Real.sin (θ / 2) ^ 2 * (nx * mx + ny * my + nz * mz) * hnm
    · change _ = h.1 1
      rw [← hx, hsin2]
      linear_combination
        2 * Real.sin (θ / 2) * Real.cos (θ / 2) * nx * hm -
        2 * Real.sin (θ / 2) * Real.cos (θ / 2) * mx * hnm +
        2 * Real.sin (θ / 2) ^ 2 * (my * nz - mz * ny) * hnm
    · change _ = h.1 2
      rw [← hy, hsin2]
      linear_combination
        2 * Real.sin (θ / 2) * Real.cos (θ / 2) * ny * hm -
        2 * Real.sin (θ / 2) * Real.cos (θ / 2) * my * hnm -
        2 * Real.sin (θ / 2) ^ 2 * (mx * nz - mz * nx) * hnm
    · change _ = h.1 3
      rw [← hz, hsin2]
      linear_combination
        2 * Real.sin (θ / 2) * Real.cos (θ / 2) * nz * hm -
        2 * Real.sin (θ / 2) * Real.cos (θ / 2) * mz * hnm +
        2 * Real.sin (θ / 2) ^ 2 * (mx * ny - my * nx) * hnm
  rw [← hcomm_eq]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top u) (Subgroup.mem_top v)

/-- One-parameter subgroups `exp(t X_k)` of `SU2` for `k = 0, 1, 2`. -/
noncomputable def su2ExpMap (k : Fin 3) (t : ℝ) : SU2 :=
  match k with
  | ⟨0, _⟩ => ⟨mkVec4 (Real.cos (t / 2)) (Real.sin (t / 2)) 0 0, by
      have hsq : ‖mkVec4 (Real.cos (t / 2)) (Real.sin (t / 2)) 0 0‖ ^ 2 = 1 := by
        rw [norm_sq_vec4]; simp only [mkVec4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination Real.cos_sq_add_sin_sq (t / 2)
      nlinarith [norm_nonneg (mkVec4 (Real.cos (t / 2)) (Real.sin (t / 2)) 0 0)]⟩
  | ⟨1, _⟩ => ⟨mkVec4 (Real.cos (t / 2)) 0 (Real.sin (t / 2)) 0, by
      have hsq : ‖mkVec4 (Real.cos (t / 2)) 0 (Real.sin (t / 2)) 0‖ ^ 2 = 1 := by
        rw [norm_sq_vec4]; simp only [mkVec4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination Real.cos_sq_add_sin_sq (t / 2)
      nlinarith [norm_nonneg (mkVec4 (Real.cos (t / 2)) 0 (Real.sin (t / 2)) 0)]⟩
  | ⟨2, _⟩ => ⟨mkVec4 (Real.cos (t / 2)) 0 0 (Real.sin (t / 2)), by
      have hsq : ‖mkVec4 (Real.cos (t / 2)) 0 0 (Real.sin (t / 2))‖ ^ 2 = 1 := by
        rw [norm_sq_vec4]; simp only [mkVec4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination Real.cos_sq_add_sin_sq (t / 2)
      nlinarith [norm_nonneg (mkVec4 (Real.cos (t / 2)) 0 0 (Real.sin (t / 2)))]⟩

lemma su2ExpMap_zero (k : Fin 3) : su2ExpMap k 0 = 1 := by
  have h1 : (1 : SU2).1 = mkVec4 1 0 0 0 := rfl
  fin_cases k <;> (apply Subtype.ext; rw [h1]; ext i; fin_cases i <;> simp [su2ExpMap, mkVec4])

lemma su2ExpMap_add (k : Fin 3) (s t : ℝ) :
    su2ExpMap k (s + t) = su2ExpMap k s * su2ExpMap k t := by
  have h1 : (s + t) / 2 = s / 2 + t / 2 := by ring
  fin_cases k <;>
  · apply Subtype.ext; ext i
    change (su2ExpMap _ (s + t)).1 i = (qmulVec (su2ExpMap _ s).1 (su2ExpMap _ t).1) i
    fin_cases i <;>
      simp only [su2ExpMap, qmulVec, mkVec4, h1, Real.cos_add, Real.sin_add,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      ring_nf

/-- Lie-algebra generators `su2Gen k = -i J_k` for `k = 0, 1, 2`. -/
noncomputable def su2Gen (k : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  match k with
  | ⟨0, _⟩ => -Complex.I • spinJx 1
  | ⟨1, _⟩ => -Complex.I • spinJy 1
  | ⟨2, _⟩ => -Complex.I • spinJz 1

lemma su2Gen_eq_of (k : Fin 3) :
    su2Gen k = match k with
      | ⟨0, _⟩ => Matrix.of ![![0, -Complex.I / 2], ![-Complex.I / 2, 0]]
      | ⟨1, _⟩ => Matrix.of ![![0, 1 / 2], ![-1 / 2, 0]]
      | ⟨2, _⟩ => Matrix.of ![![Complex.I / 2, 0], ![0, -Complex.I / 2]] := by
  fin_cases k <;>
  · ext r c; fin_cases r <;> fin_cases c <;>
    · simp only [su2Gen, spinJx, spinJy, spinJz, spinJp, spinJm, spinM,
        Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.conjTranspose_apply,
        Matrix.of_apply, Matrix.diagonal_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
        Fin.zero_eta, Fin.mk_one, Fin.val_zero, Fin.val_one]
      norm_num
      try ring_nf
      try (simp [Complex.I_sq]; norm_num)

lemma hasDerivAt_su2FundRep_expMap (k : Fin 3) :
    HasDerivAt (fun t : ℝ ↦ su2FundRep.toFun (su2ExpMap k t)) (su2Gen k) 0 := by
  have hcos : HasDerivAt (fun t : ℝ ↦ (Real.cos (t / 2) : ℂ)) 0 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.cos (t / 2)) 0 0 := by
      have h := (Real.hasDerivAt_cos (0 / 2 : ℝ)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).div_const 2)
      convert h using 1
      · rfl
      · simp
    exact h1.ofReal_comp
  have hsin : HasDerivAt (fun t : ℝ ↦ (Real.sin (t / 2) : ℂ)) (1 / 2 : ℂ) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.sin (t / 2)) (1 / 2 : ℝ) 0 := by
      have h := (Real.hasDerivAt_sin (0 / 2 : ℝ)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).div_const 2)
      convert h using 1
      · rfl
      · norm_num
    simpa using h1.ofReal_comp
  have hsinI : HasDerivAt (fun t : ℝ ↦ (Real.sin (t / 2) : ℂ) * Complex.I) (Complex.I / 2) 0 := by
    simpa [div_eq_mul_inv, mul_comm] using hsin.mul_const Complex.I
  have hnsinI : HasDerivAt (fun t : ℝ ↦ -((Real.sin (t / 2) : ℂ) * Complex.I)) (-Complex.I / 2) 0 := by
    simpa [neg_div] using hsinI.fun_neg
  have hnsin : HasDerivAt (fun t : ℝ ↦ -(Real.sin (t / 2) : ℂ)) (-1 / 2 : ℂ) 0 := by
    simpa [neg_div] using hsin.fun_neg
  have hcos_add_sinI : HasDerivAt (fun t : ℝ ↦ (Real.cos (t / 2) : ℂ) + (Real.sin (t / 2) : ℂ) * Complex.I)
      (Complex.I / 2) 0 := by
    simpa using hcos.fun_add hsinI
  have hcos_sub_sinI : HasDerivAt (fun t : ℝ ↦ (Real.cos (t / 2) : ℂ) - (Real.sin (t / 2) : ℂ) * Complex.I)
      (-Complex.I / 2) 0 := by
    simpa [neg_div] using hcos.fun_sub hsinI
  rw [su2Gen_eq_of k]
  refine hasDerivAt_pi.mpr fun r ↦ hasDerivAt_pi.mpr fun c ↦ ?_
  fin_cases k <;> fin_cases r <;> fin_cases c <;>
  · simp only [su2FundRep, su2FundMat, su2ExpMap, mkVec4_0, mkVec4_1, mkVec4_2, mkVec4_3,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
      Fin.zero_eta, Fin.mk_one, Fin.isValue,
      Complex.ofReal_zero, zero_mul, add_zero, sub_zero, zero_sub, zero_add, neg_zero]
    first
    | exact hcos
    | exact hsin
    | exact hnsin
    | exact hsinI
    | exact hnsinI
    | exact hcos_add_sinI
    | exact hcos_sub_sinI
    | exact hasDerivAt_const (0 : ℝ) (0 : ℂ)

/-- Orthogonal `3 × 3` Adjoint matrix `Ad(h) ∈ SO(3)` of `h ∈ SU2`. -/
def su2AdMat (h : SU2) : Matrix (Fin 3) (Fin 3) ℝ :=
  let a := h.1 0; let b := h.1 1; let c := h.1 2; let d := h.1 3
  Matrix.of
    ![![a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2, 2 * (b * c - a * d), 2 * (b * d + a * c)],
      ![2 * (b * c + a * d), a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2, 2 * (c * d - a * b)],
      ![2 * (b * d - a * c), 2 * (c * d + a * b), a ^ 2 - b ^ 2 - c ^ 2 + d ^ 2]]

lemma su2AdMat_orth (h : SU2) : (su2AdMat h)ᵀ * su2AdMat h = 1 := by
  have hh : h.1 0 ^ 2 + h.1 1 ^ 2 + h.1 2 ^ 2 + h.1 3 ^ 2 = 1 := by
    have := norm_sq_vec4 h.1; rw [h.2, one_pow] at this; exact this.symm
  ext r c; fin_cases r <;> fin_cases c <;>
  · simp only [su2AdMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      Matrix.of_apply, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, ↓reduceIte, Fin.isValue, Fin.reduceEq]
    first
    | linear_combination (h.1 0 ^ 2 + h.1 1 ^ 2 + h.1 2 ^ 2 + h.1 3 ^ 2 + 1) * hh
    | ring

lemma su2AdMat_conj (h : SU2) (k : Fin 3) :
    su2FundRep.toFun h * su2Gen k * (su2FundRep.toFun h)ᴴ =
      ∑ l : Fin 3, (su2AdMat h l k : ℂ) • su2Gen l := by
  ext r c
  rw [Fin.sum_univ_three]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, su2Gen_eq_of]
  fin_cases k <;> fin_cases r <;> fin_cases c <;>
  · simp only [su2FundRep, su2FundMat, su2AdMat, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Complex.star_def, map_add, map_sub, map_neg, map_mul,
      Complex.conj_ofReal, Complex.conj_I]
    have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
    push_cast
    ring_nf
    try simp only [Complex.I_sq, hI3]
    try ring

lemma su2Gen_zero_imp_trivial :
    (∀ k : Fin 3, su2Gen k = 0) → ∀ h : SU2, su2FundRep.toFun h = 1 := by
  intro hall
  have h2 := congr_fun (congr_fun (hall 2) 0) 0
  rw [su2Gen_eq_of 2] at h2
  simp at h2

end Hudson
