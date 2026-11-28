/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import ChallengeDefs
import Hudson.Basic
import Hudson.SphereHarmonicLaplacian
import Hudson.ZeroLocusSphereSteps

/-!
# Sphere Specialization of Lemma 3.1

Proves `lemma_3_1_zero_locus_sphere`: every non-zero homogeneous harmonic polynomial
`P ∈ ℂ[x, y, z]` of degree `j ≥ 1` vanishes at some point `n₀ ∈ S²`.
-/

open scoped BigOperators
open MvPolynomial

namespace Hudson

set_option maxHeartbeats 800000 in
private lemma sp_step5a_derivs
    (j : ℕ) (hj : 1 ≤ j) (P : MvPolynomial (Fin 3) ℂ)
    (hhom : P.IsHomogeneous j) (hharm : mvLaplacian3 P = 0)
    (hno : ∀ n0 : Sphere2, MvPolynomial.eval (fun i ↦ (n0.1 i : ℂ)) P ≠ 0)
    (hα_deriv_u : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, ∀ φ : ℝ,
        HasDerivAt (fun s ↦ spAlpha j P s φ) (spAlphaU j P u φ) u) :
    (∀ u ∈ Set.Ioo (-1 : ℝ) 1, ∀ φ : ℝ,
        HasDerivAt (fun s ↦ spAlpha j P s φ * spEu j P s φ)
          ((1 - u ^ 2) * ‖spG P u φ‖ ^ 2 * spAlphaU j P u φ ^ 2 +
            spAlpha j P u φ * (-(MvPolynomial.eval (spherePtC u φ) (polyLPhi (polyLPhi P)) *
              starRingEnd ℂ (spG P u φ)).im / (1 - u ^ 2))) u) ∧
    (∀ u ∈ Set.Ioo (-1 : ℝ) 1, ∀ φ : ℝ,
        HasDerivAt (fun t ↦ spAlpha j P u t * spEφ P u t / (1 - u ^ 2))
          (‖spG P u φ‖ ^ 2 * spAlphaPhi P u φ ^ 2 / (1 - u ^ 2) +
            spAlpha j P u φ * ((MvPolynomial.eval (spherePtC u φ) (polyLPhi (polyLPhi P)) *
              starRingEnd ℂ (spG P u φ)).im / (1 - u ^ 2))) φ) := by
  let g := spG P
  have hg_ne : ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ φ : ℝ, g u φ ≠ 0 := by
    intro u hu φ
    have hclamp : max (-1 : ℝ) (min 1 u) = u := by rw [min_eq_right hu.2, max_eq_right hu.1]
    have hpt : (fun i ↦ ((spherePtS2 u φ).1 i : ℂ)) = spherePtC u φ := by
      ext i; fin_cases i <;> simp [spherePtS2, spherePtVec, spherePtC, mkVec3, hclamp]
    have := hno (spherePtS2 u φ)
    rwa [hpt] at this
  have hg_cont : Continuous (Function.uncurry g) := continuous_eval_spherePtC P
  let gu := spGu j P
  let gφ := spGφ P
  let αu := spAlphaU j P
  let αφ := spAlphaPhi P
  let α := spAlpha j P
  have hgu_cont : ∀ φ : ℝ, ContinuousOn (fun u ↦ gu u φ) (Set.Ioo (-1 : ℝ) 1) := by
    intro φ
    refine ((continuous_eval_spherePtC (polyMu j P)).comp
      (continuous_id.prodMk continuous_const)).continuousOn.div
      (Complex.continuous_ofReal.comp (continuous_const.sub (continuous_id.pow 2))).continuousOn
      fun u hu ↦ Complex.ofReal_ne_zero.mpr (by nlinarith [hu.1, hu.2] : 1 - u ^ 2 ≠ 0)
  have hgφ_cont : Continuous (Function.uncurry gφ) := continuous_eval_spherePtC (polyLPhi P)
  have hαφ_cont : ContinuousOn (Function.uncurry αφ) (Set.Icc (-1 : ℝ) 1 ×ˢ Set.univ) :=
    Complex.continuous_im.comp_continuousOn
      (hgφ_cont.continuousOn.div hg_cont.continuousOn fun p hp ↦ hg_ne p.1 hp.1 p.2)
  let Eu := spEu j P
  let Eφ := spEφ P
  have hEu_eq : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, ∀ φ : ℝ,
      Eu u φ = (1 - u ^ 2) * ‖g u φ‖ ^ 2 * αu u φ := by
    intro u hu φ
    have h1u : 1 - u ^ 2 ≠ 0 := by nlinarith [hu.1, hu.2]
    have hne := hg_ne u ⟨hu.1.le, hu.2.le⟩ φ
    dsimp only [g, spG] at hne
    dsimp [Eu, spEu, αu, spAlphaU, gu, spGu, g, spG]
    rw [div_eq_mul_inv, Complex.inv_def, Complex.normSq_eq_norm_sq]
    simp only [Complex.mul_im, Complex.mul_re, Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.conj_re, Complex.conj_im, mul_zero, add_zero, sub_zero]
    field_simp [h1u, norm_ne_zero_iff.mpr hne]
    ring
  have hEφ_eq : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, ∀ φ : ℝ, Eφ u φ = ‖g u φ‖ ^ 2 * αφ u φ := by
    intro u hu φ
    have hne := hg_ne u ⟨hu.1.le, hu.2.le⟩ φ
    dsimp only [g, spG] at hne
    dsimp [Eφ, spEφ, αφ, spAlphaPhi, gφ, spGφ, g, spG]
    rw [div_eq_mul_inv, Complex.inv_def, Complex.normSq_eq_norm_sq]
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
      Complex.conj_im, mul_zero, add_zero, sub_zero]
    field_simp [norm_ne_zero_iff.mpr hne]
    ring
  have hflux_deriv : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, ∀ φ : ℝ,
      HasDerivAt (fun s ↦ α s φ * Eu s φ)
        ((1 - u ^ 2) * ‖g u φ‖ ^ 2 * αu u φ ^ 2 +
          α u φ * (-(MvPolynomial.eval (spherePtC u φ) (polyLPhi (polyLPhi P)) *
            starRingEnd ℂ (g u φ)).im / (1 - u ^ 2))) u := by
    intro u hu φ
    have h1u : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    have hd_mu := hasDerivAt_polyMu_add_polyLPhi hj hhom hharm hu φ
    have hd_g := hasDerivAt_eval_spherePtC_u hhom hu φ
    have hd_conj : HasDerivAt (fun s ↦ starRingEnd ℂ (g s φ)) (starRingEnd ℂ (gu u φ)) u :=
      Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt u hd_g
    have hd_prod := hd_mu.mul hd_conj
    have hd_Eu : HasDerivAt (fun s ↦ Eu s φ)
        (-(MvPolynomial.eval (spherePtC u φ) (polyLPhi (polyLPhi P)) *
          starRingEnd ℂ (g u φ)).im / (1 - u ^ 2)) u := by
      have h1 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt u hd_prod
      convert h1 using 1
      have him_self : (MvPolynomial.eval (spherePtC u φ) (polyMu j P) * starRingEnd ℂ (gu u φ)).im = 0 := by
        dsimp [gu, spGu]
        rw [map_div₀, Complex.conj_ofReal, mul_div_assoc', Complex.div_ofReal_im,
          Complex.mul_conj, Complex.ofReal_im, zero_div]
      have him_diag : (-(((j * (j + 1) : ℕ) : ℂ) * MvPolynomial.eval (spherePtC u φ) P) * starRingEnd ℂ (g u φ)).im = 0 := by
        dsimp only [g, spG]
        rw [neg_mul, mul_assoc, Complex.mul_conj, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
          Complex.neg_im, Complex.ofReal_im, neg_zero]
      simp only [Complex.imCLM_apply, Complex.add_im, sub_mul, Complex.sub_im, him_self, him_diag,
        add_zero, zero_sub, div_mul_eq_mul_div, Complex.div_ofReal_im]
    have hmul := (hα_deriv_u u hu φ).mul hd_Eu
    convert hmul using 1
    rw [hEu_eq u hu φ]; ring
  have hphi_deriv : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, ∀ φ : ℝ,
      HasDerivAt (fun t ↦ α u t * Eφ u t / (1 - u ^ 2))
        (‖g u φ‖ ^ 2 * αφ u φ ^ 2 / (1 - u ^ 2) +
          α u φ * ((MvPolynomial.eval (spherePtC u φ) (polyLPhi (polyLPhi P)) *
            starRingEnd ℂ (g u φ)).im / (1 - u ^ 2))) φ := by
    intro u hu φ
    have hd_αφ : HasDerivAt (fun t ↦ α u t) (αφ u φ) φ := by
      have hc : Continuous (fun t ↦ αφ u t) :=
        continuousOn_univ.mp
          (hαφ_cont.comp (continuous_const.prodMk continuous_id).continuousOn
            (fun t _ ↦ ⟨⟨hu.1.le, hu.2.le⟩, trivial⟩))
      have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 φ)
        (hc.stronglyMeasurableAtFilter MeasureTheory.volume (nhds φ)) hc.continuousAt
      simpa only [α, spAlpha] using hd.const_add (∫ s in (0 : ℝ)..u, αu s 0)
    have hd_gφ := hasDerivAt_eval_spherePtC_phi (polyLPhi P) u φ
    have hd_conj : HasDerivAt (fun t ↦ starRingEnd ℂ (g u t)) (starRingEnd ℂ (gφ u φ)) φ :=
      Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt φ (hasDerivAt_eval_spherePtC_phi P u φ)
    have hd_Eφ : HasDerivAt (fun t ↦ Eφ u t)
        ((MvPolynomial.eval (spherePtC u φ) (polyLPhi (polyLPhi P)) * starRingEnd ℂ (g u φ)).im) φ := by
      have h1 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt φ (hd_gφ.mul hd_conj)
      convert h1 using 1
      simp only [Complex.imCLM_apply, Complex.add_im, Complex.mul_conj, Complex.ofReal_im, add_zero]
    have hprod := (hd_αφ.mul hd_Eφ).div_const (1 - u ^ 2)
    convert hprod using 1
    rw [hEφ_eq u hu φ]; ring
  exact ⟨hflux_deriv, hphi_deriv⟩

set_option maxHeartbeats 1600000 in
private lemma sp_step5b_ibp
    (j : ℕ) (hj : 1 ≤ j) (P : MvPolynomial (Fin 3) ℂ)
    (hhom : P.IsHomogeneous j)
    (hno : ∀ n0 : Sphere2, MvPolynomial.eval (fun i ↦ (n0.1 i : ℂ)) P ≠ 0)
    (hα_per : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, spAlpha j P u (2 * Real.pi) = spAlpha j P u 0)
    (Mα : ℝ) (hMα_nn : 0 ≤ Mα)
    (hα_bound : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        |spAlpha j P u φ| ≤ Mα)
    (hflux_deriv : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, ∀ φ : ℝ,
        HasDerivAt (fun s ↦ spAlpha j P s φ * spEu j P s φ)
          ((1 - u ^ 2) * ‖spG P u φ‖ ^ 2 * spAlphaU j P u φ ^ 2 +
            spAlpha j P u φ * (-(MvPolynomial.eval (spherePtC u φ) (polyLPhi (polyLPhi P)) *
              starRingEnd ℂ (spG P u φ)).im / (1 - u ^ 2))) u)
    (hphi_deriv : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, ∀ φ : ℝ,
        HasDerivAt (fun t ↦ spAlpha j P u t * spEφ P u t / (1 - u ^ 2))
          (‖spG P u φ‖ ^ 2 * spAlphaPhi P u φ ^ 2 / (1 - u ^ 2) +
            spAlpha j P u φ * ((MvPolynomial.eval (spherePtC u φ) (polyLPhi (polyLPhi P)) *
              starRingEnd ℂ (spG P u φ)).im / (1 - u ^ 2))) φ) :
    ∀ u ∈ Set.Ioo (-1 : ℝ) 1, ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), spAlpha j P u φ = 0 := by
  let g := spG P
  have hg_ne : ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ φ : ℝ, g u φ ≠ 0 := by
    intro u hu φ
    have hclamp : max (-1 : ℝ) (min 1 u) = u := by rw [min_eq_right hu.2, max_eq_right hu.1]
    have hpt : (fun i ↦ ((spherePtS2 u φ).1 i : ℂ)) = spherePtC u φ := by
      ext i; fin_cases i <;> simp [spherePtS2, spherePtVec, spherePtC, mkVec3, hclamp]
    have := hno (spherePtS2 u φ)
    rwa [hpt] at this
  have hg_cont : Continuous (Function.uncurry g) := continuous_eval_spherePtC P
  let gu := spGu j P
  let gφ := spGφ P
  let αu := spAlphaU j P
  let αφ := spAlphaPhi P
  let α := spAlpha j P
  have hgu_cont : ∀ φ : ℝ, ContinuousOn (fun u ↦ gu u φ) (Set.Ioo (-1 : ℝ) 1) := by
    intro φ
    refine ((continuous_eval_spherePtC (polyMu j P)).comp
      (continuous_id.prodMk continuous_const)).continuousOn.div
      (Complex.continuous_ofReal.comp (continuous_const.sub (continuous_id.pow 2))).continuousOn
      fun u hu ↦ Complex.ofReal_ne_zero.mpr (by nlinarith [hu.1, hu.2] : 1 - u ^ 2 ≠ 0)
  have hgφ_cont : Continuous (Function.uncurry gφ) := continuous_eval_spherePtC (polyLPhi P)
  have hαφ_cont : ContinuousOn (Function.uncurry αφ) (Set.Icc (-1 : ℝ) 1 ×ˢ Set.univ) :=
    Complex.continuous_im.comp_continuousOn
      (hgφ_cont.continuousOn.div hg_cont.continuousOn fun p hp ↦ hg_ne p.1 hp.1 p.2)
  let Eu := spEu j P
  let Eφ := spEφ P
  obtain ⟨C, hC_nonneg, hC_bound⟩ := norm_eval_polyMu_le hhom
  obtain ⟨pMaxφ, _, hpMaxφ⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    (s := Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi))
    ⟨(0, 0), ⟨by norm_num, by norm_num⟩, ⟨le_rfl, by positivity⟩⟩
    (hαφ_cont.mono fun p hp ↦ ⟨hp.1, trivial⟩).abs
  let Mφ : ℝ := |αφ pMaxφ.1 pMaxφ.2|
  let Q : ℝ → ℝ → ℝ := fun u φ ↦
    (1 - u ^ 2) * ‖g u φ‖ ^ 2 * αu u φ ^ 2 + ‖g u φ‖ ^ 2 * αφ u φ ^ 2 / (1 - u ^ 2)
  have hQ_nonneg : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, ∀ φ : ℝ, 0 ≤ Q u φ := fun u hu φ ↦ by
    have h1u : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    dsimp [Q]; positivity
  have hQ_cont : ContinuousOn (Function.uncurry Q) (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.univ) := by
    have hgu_2d : ContinuousOn (fun p : ℝ × ℝ ↦ gu p.1 p.2) (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.univ) :=
      (continuous_eval_spherePtC (polyMu j P)).continuousOn.div
        (Complex.continuous_ofReal.comp (continuous_const.sub (continuous_fst.pow 2))).continuousOn
        fun p hp ↦ Complex.ofReal_ne_zero.mpr (by nlinarith [hp.1.1, hp.1.2] : 1 - p.1 ^ 2 ≠ 0)
    have hαu_2d : ContinuousOn (Function.uncurry αu) (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.univ) :=
      Complex.continuous_im.comp_continuousOn
        (hgu_2d.div hg_cont.continuousOn fun p hp ↦ hg_ne p.1 ⟨hp.1.1.le, hp.1.2.le⟩ p.2)
    have hαφ_2d : ContinuousOn (Function.uncurry αφ) (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.univ) :=
      hαφ_cont.mono fun p hp ↦ ⟨⟨hp.1.1.le, hp.1.2.le⟩, trivial⟩
    have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ (1 - p.1 ^ 2) * ‖g p.1 p.2‖ ^ 2 * αu p.1 p.2 ^ 2)
        (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.univ) :=
      (((continuous_const.sub (continuous_fst.pow 2)).continuousOn).mul
        (hg_cont.norm.pow 2).continuousOn).mul (hαu_2d.pow 2)
    have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ ‖g p.1 p.2‖ ^ 2 * αφ p.1 p.2 ^ 2 / (1 - p.1 ^ 2))
        (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.univ) :=
      ((hg_cont.norm.pow 2).continuousOn.mul (hαφ_2d.pow 2)).div
        (continuous_const.sub (continuous_fst.pow 2)).continuousOn
        fun p hp ↦ by nlinarith [hp.1.1, hp.1.2]
    exact h1.add h2
  obtain ⟨pMaxg, _, hpMaxg⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    (s := Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi))
    ⟨(0, 0), ⟨by norm_num, by norm_num⟩, ⟨le_rfl, by positivity⟩⟩ hg_cont.norm.continuousOn
  let Mg : ℝ := ‖g pMaxg.1 pMaxg.2‖
  have hQ_int_bound : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∫ u in (-1 + ε)..(1 - ε), ∫ φ in (0 : ℝ)..(2 * Real.pi), Q u φ ≤
        4 * Real.pi * Mα * C * Mg * Real.sqrt (2 * ε) := by
    intro ε hε_pos hε_lt
    have hle : -1 + ε ≤ 1 - ε := by linarith
    let Au : ℝ → ℝ → ℝ := fun u φ ↦
      (1 - u ^ 2) * ‖g u φ‖ ^ 2 * αu u φ ^ 2 +
        α u φ * (-(MvPolynomial.eval (spherePtC u φ) (polyLPhi (polyLPhi P)) *
          starRingEnd ℂ (g u φ)).im / (1 - u ^ 2))
    let Aφ : ℝ → ℝ → ℝ := fun u φ ↦
      ‖g u φ‖ ^ 2 * αφ u φ ^ 2 / (1 - u ^ 2) +
        α u φ * ((MvPolynomial.eval (spherePtC u φ) (polyLPhi (polyLPhi P)) *
          starRingEnd ℂ (g u φ)).im / (1 - u ^ 2))
    have hQ_eq : ∀ u φ, Q u φ = Au u φ + Aφ u φ := fun u φ ↦ by dsimp [Q, Au, Aφ]; ring
    have hα_2d : ContinuousOn (Function.uncurry α)
        (Set.Icc (-1 + ε) (1 - ε) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) := by
      have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..p.1, αu s 0)
          (Set.Icc (-1 + ε) (1 - ε) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) := by
        have hαu0 : ContinuousOn (fun s ↦ αu s 0) (Set.Ioo (-1 : ℝ) 1) :=
          Complex.continuous_im.comp_continuousOn
            ((hgu_cont 0).div (hg_cont.comp (continuous_id.prodMk continuous_const)).continuousOn
              fun r hr ↦ hg_ne r ⟨hr.1.le, hr.2.le⟩ 0)
        have hprim : ContinuousOn (fun u ↦ ∫ s in (0 : ℝ)..u, αu s 0) (Set.Icc (-1 + ε) (1 - ε)) := by
          intro u hu
          have hu_in : u ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
          exact (hasDerivAt_integral_of_continuousOn_Ioo hαu0 ⟨by norm_num, by norm_num⟩ hu_in).continuousAt.continuousWithinAt
        exact hprim.comp continuous_fst.continuousOn (fun p hp ↦ hp.1)
      have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ ∫ t in (0 : ℝ)..p.2, αφ p.1 t)
          (Set.Icc (-1 + ε) (1 - ε) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) := by
        rw [Metric.continuousOn_iff]
        intro p0 hp0 η hη
        have huc : UniformContinuousOn (Function.uncurry αφ)
            (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
          (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
            (hαφ_cont.mono fun p hp ↦ ⟨hp.1, trivial⟩)
        rw [Metric.uniformContinuousOn_iff] at huc
        have hden : 0 < 2 * Real.pi + Mφ + 1 := by
          have : 0 ≤ Mφ := abs_nonneg _; positivity
        obtain ⟨δ1, hδ1_pos, hδ1⟩ := huc (η / (2 * (2 * Real.pi + Mφ + 1))) (by positivity)
        let δ := min δ1 (η / (2 * (2 * Real.pi + Mφ + 1)))
        refine ⟨δ, lt_min hδ1_pos (by positivity), fun p hp hdist ↦ ?_⟩
        rw [Real.dist_eq]
        have hp1_in : p.1 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
        have hp01_in : p0.1 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hp0.1.1], by linarith [hp0.1.2]⟩
        have hint_p : IntervalIntegrable (fun t ↦ αφ p.1 t) MeasureTheory.volume 0 p.2 :=
          (hαφ_cont.comp (continuous_const.prodMk continuous_id).continuousOn
            (fun t _ ↦ ⟨hp1_in, trivial⟩)).intervalIntegrable
        have hint_p0 : IntervalIntegrable (fun t ↦ αφ p0.1 t) MeasureTheory.volume 0 p0.2 :=
          (hαφ_cont.comp (continuous_const.prodMk continuous_id).continuousOn
            (fun t _ ↦ ⟨hp01_in, trivial⟩)).intervalIntegrable
        have hint_mid : IntervalIntegrable (fun t ↦ αφ p.1 t) MeasureTheory.volume 0 p0.2 :=
          (hαφ_cont.comp (continuous_const.prodMk continuous_id).continuousOn
            (fun t _ ↦ ⟨hp1_in, trivial⟩)).intervalIntegrable
        have hint_tail : IntervalIntegrable (fun t ↦ αφ p.1 t) MeasureTheory.volume p0.2 p.2 :=
          (hαφ_cont.comp (continuous_const.prodMk continuous_id).continuousOn
            (fun t _ ↦ ⟨hp1_in, trivial⟩)).intervalIntegrable
        have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_mid hint_tail
        have hdiff : (∫ t in (0 : ℝ)..p.2, αφ p.1 t) - (∫ t in (0 : ℝ)..p0.2, αφ p0.1 t) =
            (∫ t in (0 : ℝ)..p0.2, (αφ p.1 t - αφ p0.1 t)) + ∫ t in p0.2..p.2, αφ p.1 t := by
          rw [← hsplit, intervalIntegral.integral_sub hint_mid hint_p0]; ring
        rw [hdiff]
        have hterm1 : |∫ t in (0 : ℝ)..p0.2, (αφ p.1 t - αφ p0.1 t)| ≤
            (η / (2 * (2 * Real.pi + Mφ + 1))) * (2 * Real.pi) := by
          have hle1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := p0.2)
            (C := η / (2 * (2 * Real.pi + Mφ + 1)))
            (f := fun t ↦ αφ p.1 t - αφ p0.1 t) fun t ht ↦ ?_
          · rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hp0.2.1] at hle1
            have hnn : 0 ≤ η / (2 * (2 * Real.pi + Mφ + 1)) := by positivity
            nlinarith [hp0.2.2]
          · rw [Set.uIoc_of_le hp0.2.1] at ht
            have ht_mem : t ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := ⟨ht.1.le, ht.2.trans hp0.2.2⟩
            have hd1 : dist (p.1, t) (p0.1, t) < δ1 := by
              rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
              have := (le_max_left (dist p.1 p0.1) (dist p.2 p0.2)).trans_lt hdist
              exact lt_of_lt_of_le this (min_le_left _ _)
            simpa [Function.uncurry, Real.dist_eq, Real.norm_eq_abs] using
              (hδ1 (p.1, t) ⟨hp1_in, ht_mem⟩ (p0.1, t) ⟨hp01_in, ht_mem⟩ hd1).le
        have hterm2 : |∫ t in p0.2..p.2, αφ p.1 t| ≤ Mφ * (η / (2 * (2 * Real.pi + Mφ + 1))) := by
          have hle2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := p0.2) (b := p.2) (C := Mφ)
            (f := fun t ↦ αφ p.1 t) fun t ht ↦ by
              have ht_mem : t ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
                rcases le_total p0.2 p.2 with hle' | hge'
                · rw [Set.uIoc_of_le hle'] at ht
                  exact ⟨hp0.2.1.trans ht.1.le, ht.2.trans hp.2.2⟩
                · rw [Set.uIoc_of_ge hge'] at ht
                  exact ⟨hp.2.1.trans ht.1.le, ht.2.trans hp0.2.2⟩
              simpa [Real.norm_eq_abs] using hpMaxφ (a := (p.1, t)) ⟨hp1_in, ht_mem⟩
          rw [Real.norm_eq_abs] at hle2
          have hd2 : |p.2 - p0.2| ≤ η / (2 * (2 * Real.pi + Mφ + 1)) := by
            have := (le_max_right (dist p.1 p0.1) (dist p.2 p0.2)).trans_lt hdist
            rw [Real.dist_eq] at this
            exact (lt_of_lt_of_le this (min_le_right _ _)).le
          have hMφ_nn : 0 ≤ Mφ := abs_nonneg _
          nlinarith
        have hsum_lt : (η / (2 * (2 * Real.pi + Mφ + 1))) * (2 * Real.pi) +
            Mφ * (η / (2 * (2 * Real.pi + Mφ + 1))) < η := by
          have hcomb : (η / (2 * (2 * Real.pi + Mφ + 1))) * (2 * Real.pi) +
              Mφ * (η / (2 * (2 * Real.pi + Mφ + 1))) =
              η * (2 * Real.pi + Mφ) / (2 * (2 * Real.pi + Mφ + 1)) := by ring
          rw [hcomb, div_lt_iff₀ (by positivity)]
          have : 0 ≤ Mφ := abs_nonneg _
          nlinarith [Real.pi_pos]
        exact (abs_add_le _ _).trans_lt (lt_of_le_of_lt (add_le_add hterm1 hterm2) hsum_lt)
      exact h1.add h2
    have hAu_cont : ContinuousOn (Function.uncurry Au)
        (Set.Icc (-1 + ε) (1 - ε) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) := by
      have hgu_2d : ContinuousOn (fun p : ℝ × ℝ ↦ gu p.1 p.2)
          (Set.Icc (-1 + ε) (1 - ε) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
        (continuous_eval_spherePtC (polyMu j P)).continuousOn.div
          (Complex.continuous_ofReal.comp (continuous_const.sub (continuous_fst.pow 2))).continuousOn
          fun p hp ↦ Complex.ofReal_ne_zero.mpr (by nlinarith [hp.1.1, hp.1.2, hε_pos] : 1 - p.1 ^ 2 ≠ 0)
      have hαu_2d : ContinuousOn (Function.uncurry αu)
          (Set.Icc (-1 + ε) (1 - ε) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
        Complex.continuous_im.comp_continuousOn
          (hgu_2d.div hg_cont.continuousOn fun p hp ↦ hg_ne p.1 ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩ p.2)
      have h1 := (((continuous_const.sub (continuous_fst.pow 2)).continuousOn).mul
        (hg_cont.norm.pow 2).continuousOn).mul (hαu_2d.pow 2)
      have h2 := hα_2d.mul
        (((Complex.continuous_im.comp ((continuous_eval_spherePtC (polyLPhi (polyLPhi P))).mul
          (Complex.conjCLE.continuous.comp hg_cont))).neg).continuousOn.div
          (continuous_const.sub (continuous_fst.pow 2)).continuousOn
          fun p hp ↦ by nlinarith [hp.1.1, hp.1.2, hε_pos])
      exact h1.add h2
    have hAφ_cont : ContinuousOn (Function.uncurry Aφ)
        (Set.Icc (-1 + ε) (1 - ε) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) := by
      have hαφ_box : ContinuousOn (Function.uncurry αφ)
          (Set.Icc (-1 + ε) (1 - ε) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
        hαφ_cont.mono fun p hp ↦ ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, trivial⟩
      have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ ‖g p.1 p.2‖ ^ 2 * αφ p.1 p.2 ^ 2 / (1 - p.1 ^ 2))
          (Set.Icc (-1 + ε) (1 - ε) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
        ((hg_cont.norm.pow 2).continuousOn.mul (hαφ_box.pow 2)).div
          (continuous_const.sub (continuous_fst.pow 2)).continuousOn
          fun p hp ↦ by nlinarith [hp.1.1, hp.1.2, hε_pos]
      have h2 := hα_2d.mul
        ((Complex.continuous_im.comp ((continuous_eval_spherePtC (polyLPhi (polyLPhi P))).mul
          (Complex.conjCLE.continuous.comp hg_cont))).continuousOn.div
          (continuous_const.sub (continuous_fst.pow 2)).continuousOn
          fun p hp ↦ by nlinarith [hp.1.1, hp.1.2, hε_pos])
      exact h1.add h2
    have hAφ_zero : ∀ u ∈ Set.uIcc (-1 + ε) (1 - ε),
        ∫ φ in (0 : ℝ)..(2 * Real.pi), Aφ u φ = 0 := by
      intro u hu
      rw [Set.uIcc_of_le hle] at hu
      have hu_in : u ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hint : IntervalIntegrable (fun φ ↦ Aφ u φ) MeasureTheory.volume 0 (2 * Real.pi) :=
        (hAφ_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun φ hφ ↦ ⟨hu, hφ⟩)).intervalIntegrable_of_Icc (by positivity)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun φ ↦ α u φ * Eφ u φ / (1 - u ^ 2))
        (fun φ _ ↦ hphi_deriv u hu_in φ) hint
      rw [hftc, hα_per u hu_in]
      have hEφ_per : Eφ u (2 * Real.pi) = Eφ u 0 := by
        dsimp [Eφ, spEφ, gφ, spGφ, g, spG]
        rw [show (2 * Real.pi : ℝ) = 0 + 2 * Real.pi by ring, spherePtC_add_two_pi]
      rw [hEφ_per, sub_self]
    have hinner_eq : ∀ u ∈ Set.uIcc (-1 + ε) (1 - ε),
        ∫ φ in (0 : ℝ)..(2 * Real.pi), Q u φ = ∫ φ in (0 : ℝ)..(2 * Real.pi), Au u φ := by
      intro u hu
      rw [Set.uIcc_of_le hle] at hu
      have hi1 : IntervalIntegrable (fun φ ↦ Au u φ) MeasureTheory.volume 0 (2 * Real.pi) :=
        (hAu_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun φ hφ ↦ ⟨hu, hφ⟩)).intervalIntegrable_of_Icc (by positivity)
      have hi2 : IntervalIntegrable (fun φ ↦ Aφ u φ) MeasureTheory.volume 0 (2 * Real.pi) :=
        (hAφ_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun φ hφ ↦ ⟨hu, hφ⟩)).intervalIntegrable_of_Icc (by positivity)
      simp_rw [hQ_eq u]
      rw [intervalIntegral.integral_add hi1 hi2, hAφ_zero u (by rwa [Set.uIcc_of_le hle]), add_zero]
    rw [intervalIntegral.integral_congr hinner_eq]
    have hint_Au : MeasureTheory.IntegrableOn (Function.uncurry Au)
        (Set.Ioc (-1 + ε) (1 - ε) ×ˢ Set.Ioc (0 : ℝ) (2 * Real.pi))
        (MeasureTheory.volume.prod MeasureTheory.volume) :=
      (hAu_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    have hswap : ∫ u in (-1 + ε)..(1 - ε), ∫ φ in (0 : ℝ)..(2 * Real.pi), Au u φ =
        ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ u in (-1 + ε)..(1 - ε), Au u φ := by
      rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      simp_rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
        intervalIntegral.integral_of_le hle]
      have hint_prod : MeasureTheory.Integrable (Function.uncurry Au)
          ((MeasureTheory.volume.restrict (Set.Ioc (-1 + ε) (1 - ε))).prod
            (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))) := by
        rw [MeasureTheory.Measure.prod_restrict]; exact hint_Au
      exact MeasureTheory.integral_integral_swap hint_prod
    rw [hswap]
    have hftc_u : ∀ φ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        ∫ u in (-1 + ε)..(1 - ε), Au u φ =
          α (1 - ε) φ * Eu (1 - ε) φ - α (-1 + ε) φ * Eu (-1 + ε) φ := by
      intro φ hφ
      rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hφ
      have hint_u : IntervalIntegrable (fun u ↦ Au u φ) MeasureTheory.volume (-1 + ε) (1 - ε) :=
        (hAu_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun u hu ↦ ⟨hu, hφ⟩)).intervalIntegrable_of_Icc hle
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun u ↦ α u φ * Eu u φ)
        (fun u hu ↦ by
          rw [Set.uIcc_of_le hle] at hu
          exact hflux_deriv u ⟨by linarith [hu.1], by linarith [hu.2]⟩ φ) hint_u
    rw [intervalIntegral.integral_congr hftc_u]
    have hbound_pt : ∀ φ ∈ Set.uIoc (0 : ℝ) (2 * Real.pi),
        ‖α (1 - ε) φ * Eu (1 - ε) φ - α (-1 + ε) φ * Eu (-1 + ε) φ‖ ≤
          2 * Mα * C * Mg * Real.sqrt (2 * ε) := by
      intro φ hφ
      rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hφ
      have hφ_mem : φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := ⟨hφ.1.le, hφ.2⟩
      have hEu_b : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, |Eu u φ| ≤ C * Mg * Real.sqrt (1 - u ^ 2) := by
        intro u hu
        have h1 : |Eu u φ| ≤ ‖MvPolynomial.eval (spherePtC u φ) (polyMu j P) * starRingEnd ℂ (g u φ)‖ :=
          Complex.abs_im_le_norm _
        rw [norm_mul, Complex.norm_conj] at h1
        have h2 := hC_bound u ⟨hu.1.le, hu.2.le⟩ φ
        have h3 : ‖g u φ‖ ≤ Mg := hpMaxg ⟨⟨hu.1.le, hu.2.le⟩, hφ_mem⟩
        have h4 : ‖MvPolynomial.eval (spherePtC u φ) (polyMu j P)‖ * ‖g u φ‖ ≤
            (C * Real.sqrt (1 - u ^ 2)) * Mg :=
          mul_le_mul h2 h3 (norm_nonneg _) (mul_nonneg hC_nonneg (Real.sqrt_nonneg _))
        linarith
      have hMg_nn : 0 ≤ Mg := norm_nonneg _
      have hb1 : |α (1 - ε) φ * Eu (1 - ε) φ| ≤ Mα * C * Mg * Real.sqrt (2 * ε) := by
        rw [abs_mul]
        have ha1 := hα_bound (1 - ε) ⟨by linarith, by linarith⟩ φ hφ_mem
        have he1 := hEu_b (1 - ε) ⟨by linarith, by linarith⟩
        have hsq : Real.sqrt (1 - (1 - ε) ^ 2) ≤ Real.sqrt (2 * ε) := Real.sqrt_le_sqrt (by nlinarith)
        calc |α (1 - ε) φ| * |Eu (1 - ε) φ|
            ≤ Mα * (C * Mg * Real.sqrt (1 - (1 - ε) ^ 2)) :=
              mul_le_mul ha1 he1 (abs_nonneg _) hMα_nn
          _ ≤ Mα * (C * Mg * Real.sqrt (2 * ε)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (by positivity)) hMα_nn
          _ = Mα * C * Mg * Real.sqrt (2 * ε) := by ring
      have hb2 : |α (-1 + ε) φ * Eu (-1 + ε) φ| ≤ Mα * C * Mg * Real.sqrt (2 * ε) := by
        rw [abs_mul]
        have ha2 := hα_bound (-1 + ε) ⟨by linarith, by linarith⟩ φ hφ_mem
        have he2 := hEu_b (-1 + ε) ⟨by linarith, by linarith⟩
        have hsq : Real.sqrt (1 - (-1 + ε) ^ 2) ≤ Real.sqrt (2 * ε) := Real.sqrt_le_sqrt (by nlinarith)
        calc |α (-1 + ε) φ| * |Eu (-1 + ε) φ|
            ≤ Mα * (C * Mg * Real.sqrt (1 - (-1 + ε) ^ 2)) :=
              mul_le_mul ha2 he2 (abs_nonneg _) hMα_nn
          _ ≤ Mα * (C * Mg * Real.sqrt (2 * ε)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (by positivity)) hMα_nn
          _ = Mα * C * Mg * Real.sqrt (2 * ε) := by ring
      rw [Real.norm_eq_abs]
      exact (abs_sub _ _).trans (by linarith)
    have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2 * Real.pi) hbound_pt
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hnorm_le
    linarith [le_abs_self (∫ φ in (0 : ℝ)..(2 * Real.pi),
      (α (1 - ε) φ * Eu (1 - ε) φ - α (-1 + ε) φ * Eu (-1 + ε) φ))]
  have hQ_zero : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), Q u φ = 0 := by
    intro u hu φ hφ
    by_contra hne
    have hpos : 0 < Q u φ := lt_of_le_of_ne (hQ_nonneg u hu φ) (Ne.symm hne)
    have hcont_at : ContinuousAt (Function.uncurry Q) (u, φ) :=
      (hQ_cont (u, φ) ⟨hu, trivial⟩).continuousAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hu, trivial⟩)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont_at (Q u φ / 2) (half_pos hpos)
    set ε0 : ℝ := min ((1 - |u|) / 2) (min (δ / 4) (1 / 4))
    have hε0_pos : 0 < ε0 := by
      have h1u : 0 < 1 - |u| := by have := abs_lt.mpr hu; linarith
      exact lt_min (half_pos h1u) (lt_min (by positivity) (by norm_num))
    let u1 := u - ε0 / 2
    let u2 := u + ε0 / 2
    let φ1 := max (0 : ℝ) (φ - ε0 / 2)
    let φ2 := min (2 * Real.pi) (φ + ε0 / 2)
    have hu1_gt : -1 + ε0 / 2 ≤ u1 := by
      have h1 : ε0 ≤ (1 - |u|) / 2 := min_le_left _ _
      have := neg_le_abs u; dsimp [u1]; linarith
    have hu2_lt : u2 ≤ 1 - ε0 / 2 := by
      have h1 : ε0 ≤ (1 - |u|) / 2 := min_le_left _ _
      have := le_abs_self u; dsimp [u2]; linarith
    have hφ_lt : φ1 < φ2 := by
      dsimp [φ1, φ2]
      refine max_lt (lt_min (by positivity) (by linarith [hφ.1]))
        (lt_min (by linarith [hφ.2]) (by linarith))
    have hbox_ge : ∀ u' ∈ Set.Icc u1 u2, ∀ φ' ∈ Set.Icc φ1 φ2, Q u φ / 2 ≤ Q u' φ' := by
      intro u' hu' φ' hφ'
      have hdist : dist (u', φ') (u, φ) < δ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        have hdu : |u' - u| ≤ ε0 / 2 := abs_le.mpr ⟨by dsimp [u1] at hu'; linarith, by dsimp [u2] at hu'; linarith⟩
        have hdφ : |φ' - φ| ≤ ε0 / 2 := abs_le.mpr
          ⟨by dsimp [φ1] at hφ'; linarith [le_max_right (0 : ℝ) (φ - ε0 / 2)],
           by dsimp [φ2] at hφ'; linarith [min_le_right (2 * Real.pi) (φ + ε0 / 2)]⟩
        have hε_δ : ε0 ≤ δ / 4 := (min_le_right _ _).trans (min_le_left _ _)
        exact max_lt (by linarith) (by linarith)
      have h := hδ hdist
      rw [Real.dist_eq] at h
      linarith [(abs_lt.mp h).1]
    set vol_lb : ℝ := (u2 - u1) * ((φ2 - φ1) * (Q u φ / 2))
    have hvol_pos : 0 < vol_lb := mul_pos (by dsimp [u1, u2]; linarith)
      (mul_pos (sub_pos.mpr hφ_lt) (half_pos hpos))
    set B : ℝ := 4 * Real.pi * Mα * C * Mg + 1
    have hB_pos : 0 < B := by have : 0 ≤ Mg := norm_nonneg _; positivity
    set ε : ℝ := min (ε0 / 4) ((vol_lb / (2 * B)) ^ 2 / 2)
    have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
    have hε_lt : ε < 1 / 2 := lt_of_le_of_lt (min_le_left _ _)
      (by have : ε0 ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _); linarith)
    have hε_le_u1 : -1 + ε ≤ u1 := by have := min_le_left (ε0 / 4) ((vol_lb / (2 * B)) ^ 2 / 2); linarith
    have hu2_le_ε : u2 ≤ 1 - ε := by have := min_le_left (ε0 / 4) ((vol_lb / (2 * B)) ^ 2 / 2); linarith
    have hQ_box : ContinuousOn (fun u' ↦ ∫ φ' in (0 : ℝ)..(2 * Real.pi), Q u' φ')
        (Set.Icc (-1 + ε) (1 - ε)) := by
      rw [Metric.continuousOn_iff]
      intro u0 hu0 η hη
      have huc : UniformContinuousOn (Function.uncurry Q)
          (Set.Icc (-1 + ε) (1 - ε) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
        (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
          (hQ_cont.mono fun p hp ↦ ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, trivial⟩)
      rw [Metric.uniformContinuousOn_iff] at huc
      obtain ⟨δ', hδ'_pos, hδ'⟩ := huc (η / (2 * Real.pi + 1)) (by positivity)
      refine ⟨δ', hδ'_pos, fun u' hu' hdist ↦ ?_⟩
      rw [Real.dist_eq] at hdist ⊢
      have hi1 : IntervalIntegrable (fun φ' ↦ Q u' φ') MeasureTheory.volume 0 (2 * Real.pi) :=
        (hQ_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun φ' _ ↦ ⟨⟨by linarith [hu'.1], by linarith [hu'.2]⟩, trivial⟩)).intervalIntegrable
      have hi2 : IntervalIntegrable (fun φ' ↦ Q u0 φ') MeasureTheory.volume 0 (2 * Real.pi) :=
        (hQ_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun φ' _ ↦ ⟨⟨by linarith [hu0.1], by linarith [hu0.2]⟩, trivial⟩)).intervalIntegrable
      rw [← intervalIntegral.integral_sub hi1 hi2]
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2 * Real.pi) (C := η / (2 * Real.pi + 1))
        (f := fun φ' ↦ Q u' φ' - Q u0 φ') fun φ' hφ' ↦ ?_
      · rw [Real.norm_eq_abs, sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hle
        have : η / (2 * Real.pi + 1) * (2 * Real.pi) < η := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
        linarith
      · rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hφ'
        have hd' : dist (u', φ') (u0, φ') < δ' := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]; exact hdist
        simpa [Function.uncurry, Real.dist_eq, Real.norm_eq_abs] using
          (hδ' (u', φ') ⟨hu', ⟨hφ'.1.le, hφ'.2⟩⟩ (u0, φ') ⟨hu0, ⟨hφ'.1.le, hφ'.2⟩⟩ hd').le
    have hinner_ge : ∀ u' ∈ Set.Icc u1 u2,
        (φ2 - φ1) * (Q u φ / 2) ≤ ∫ φ' in (0 : ℝ)..(2 * Real.pi), Q u' φ' := by
      intro u' hu'
      have hu'_in : u' ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hu'.1], by linarith [hu'.2]⟩
      have hc : Continuous (fun φ' ↦ Q u' φ') :=
        continuousOn_univ.mp
          (hQ_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ _ ↦ ⟨hu'_in, trivial⟩))
      have hs1 := intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 φ1)
        (hc.intervalIntegrable φ1 (2 * Real.pi))
      have hs2 := intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable φ1 φ2)
        (hc.intervalIntegrable φ2 (2 * Real.pi))
      have ha : 0 ≤ ∫ φ' in (0 : ℝ)..φ1, Q u' φ' :=
        intervalIntegral.integral_nonneg (le_max_left _ _) fun _ _ ↦ hQ_nonneg u' hu'_in _
      have hb : 0 ≤ ∫ φ' in φ2..(2 * Real.pi), Q u' φ' :=
        intervalIntegral.integral_nonneg (min_le_left _ _) fun _ _ ↦ hQ_nonneg u' hu'_in _
      have hmid : (φ2 - φ1) * (Q u φ / 2) ≤ ∫ φ' in φ1..φ2, Q u' φ' := by
        have hconst := intervalIntegral.integral_const (a := φ1) (b := φ2) (Q u φ / 2)
        rw [smul_eq_mul] at hconst; rw [← hconst]
        exact intervalIntegral.integral_mono_on hφ_lt.le (continuous_const.intervalIntegrable _ _)
          (hc.intervalIntegrable _ _) fun φ' hφ' ↦ hbox_ge u' hu' φ' hφ'
      linarith
    have houter_ge : vol_lb ≤ ∫ u' in (-1 + ε)..(1 - ε), ∫ φ' in (0 : ℝ)..(2 * Real.pi), Q u' φ' := by
      have hi_a : IntervalIntegrable (fun u' ↦ ∫ φ' in (0 : ℝ)..(2 * Real.pi), Q u' φ')
          MeasureTheory.volume (-1 + ε) u1 :=
        (hQ_box.mono fun x hx ↦ ⟨hx.1, hx.2.trans (by linarith [hu2_le_ε])⟩).intervalIntegrable_of_Icc hε_le_u1
      have hi_b : IntervalIntegrable (fun u' ↦ ∫ φ' in (0 : ℝ)..(2 * Real.pi), Q u' φ')
          MeasureTheory.volume u1 u2 :=
        (hQ_box.mono fun x hx ↦ ⟨hε_le_u1.trans hx.1, hx.2.trans hu2_le_ε⟩).intervalIntegrable_of_Icc (by dsimp [u1, u2]; linarith)
      have hi_c : IntervalIntegrable (fun u' ↦ ∫ φ' in (0 : ℝ)..(2 * Real.pi), Q u' φ')
          MeasureTheory.volume u2 (1 - ε) :=
        (hQ_box.mono fun x hx ↦ ⟨(by linarith [hε_le_u1] : -1 + ε ≤ u2).trans hx.1, hx.2⟩).intervalIntegrable_of_Icc hu2_le_ε
      have hs1 := intervalIntegral.integral_add_adjacent_intervals hi_a (hi_b.trans hi_c)
      have hs2 := intervalIntegral.integral_add_adjacent_intervals hi_b hi_c
      have ha : 0 ≤ ∫ u' in (-1 + ε)..u1, ∫ φ' in (0 : ℝ)..(2 * Real.pi), Q u' φ' :=
        intervalIntegral.integral_nonneg hε_le_u1 fun u' hu' ↦
          intervalIntegral.integral_nonneg (by positivity) fun _ _ ↦
            hQ_nonneg u' ⟨by linarith [hu'.1], by linarith [hu'.2, hu2_le_ε]⟩ _
      have hc : 0 ≤ ∫ u' in u2..(1 - ε), ∫ φ' in (0 : ℝ)..(2 * Real.pi), Q u' φ' :=
        intervalIntegral.integral_nonneg hu2_le_ε fun u' hu' ↦
          intervalIntegral.integral_nonneg (by positivity) fun _ _ ↦
            hQ_nonneg u' ⟨by linarith [hu'.1, hε_le_u1], by linarith [hu'.2]⟩ _
      have hmid : vol_lb ≤ ∫ u' in u1..u2, ∫ φ' in (0 : ℝ)..(2 * Real.pi), Q u' φ' := by
        have hconst := intervalIntegral.integral_const (a := u1) (b := u2) ((φ2 - φ1) * (Q u φ / 2))
        rw [smul_eq_mul] at hconst; rw [show vol_lb = _ from rfl, ← hconst]
        exact intervalIntegral.integral_mono_on (by dsimp [u1, u2]; linarith)
          (continuous_const.intervalIntegrable _ _) hi_b fun u' hu' ↦ hinner_ge u' hu'
      linarith
    have hub := hQ_int_bound ε hε_pos hε_lt
    have hsqrt_le : Real.sqrt (2 * ε) ≤ vol_lb / (2 * B) := by
      have h1 : 2 * ε ≤ (vol_lb / (2 * B)) ^ 2 := by
        have := min_le_right (ε0 / 4) ((vol_lb / (2 * B)) ^ 2 / 2); linarith
      calc Real.sqrt (2 * ε) ≤ Real.sqrt ((vol_lb / (2 * B)) ^ 2) := Real.sqrt_le_sqrt h1
        _ = vol_lb / (2 * B) := Real.sqrt_sq (by positivity)
    have hlt : 4 * Real.pi * Mα * C * Mg * Real.sqrt (2 * ε) ≤ vol_lb / 2 := by
      have h1 : 4 * Real.pi * Mα * C * Mg * Real.sqrt (2 * ε) ≤ B * (vol_lb / (2 * B)) := by
        have hnn : 0 ≤ 4 * Real.pi * Mα * C * Mg := by
          have : 0 ≤ Mα := hMα_nn
          have : 0 ≤ Mg := norm_nonneg _; positivity
        have hBge : 4 * Real.pi * Mα * C * Mg ≤ B := by dsimp [B]; linarith
        nlinarith [Real.sqrt_nonneg (2 * ε)]
      have hcancel : B * (vol_lb / (2 * B)) = vol_lb / 2 := by field_simp [hB_pos.ne']
      linarith
    linarith
  have hα_zero : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), α u φ = 0 := by
    intro u hu φ hφ
    have hαu0 : ∀ s ∈ Set.uIoc (0 : ℝ) u, αu s 0 = 0 := by
      intro s hs
      have hs_in : s ∈ Set.Ioo (-1 : ℝ) 1 := by
        rcases le_total 0 u with h0u | hu0
        · rw [Set.uIoc_of_le h0u] at hs; exact ⟨by linarith [hs.1], lt_of_le_of_lt hs.2 hu.2⟩
        · rw [Set.uIoc_of_ge hu0] at hs; exact ⟨lt_of_lt_of_le hu.1 hs.1.le, by linarith [hs.2]⟩
      have hq := hQ_zero s hs_in 0 ⟨le_rfl, by positivity⟩
      have h1s : 0 < 1 - s ^ 2 := by nlinarith [hs_in.1, hs_in.2]
      have hgn : 0 < ‖g s 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (hg_ne s ⟨hs_in.1.le, hs_in.2.le⟩ 0))
      have hsq : αu s 0 ^ 2 = 0 := by
        dsimp [Q] at hq
        have h2nn : 0 ≤ ‖g s 0‖ ^ 2 * αφ s 0 ^ 2 / (1 - s ^ 2) := by positivity
        nlinarith [sq_nonneg (αu s 0)]
      exact sq_eq_zero_iff.mp hsq
    have hαφ0 : ∀ t ∈ Set.uIoc (0 : ℝ) φ, αφ u t = 0 := by
      intro t ht
      rw [Set.uIoc_of_le hφ.1] at ht
      have hq := hQ_zero u hu t ⟨ht.1.le, ht.2.trans hφ.2⟩
      have h1u : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
      have hgn : 0 < ‖g u t‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (hg_ne u ⟨hu.1.le, hu.2.le⟩ t))
      have hsq : αφ u t ^ 2 = 0 := by
        dsimp [Q] at hq
        have h1nn : 0 ≤ (1 - u ^ 2) * ‖g u t‖ ^ 2 * αu u t ^ 2 := by positivity
        have hdiv0 : ‖g u t‖ ^ 2 * αφ u t ^ 2 / (1 - u ^ 2) = 0 := by
          have h2nn : 0 ≤ ‖g u t‖ ^ 2 * αφ u t ^ 2 / (1 - u ^ 2) := by positivity
          linarith
        have hmul0 : ‖g u t‖ ^ 2 * αφ u t ^ 2 = 0 := (div_eq_zero_iff.mp hdiv0).resolve_right h1u.ne'
        exact (mul_eq_zero.mp hmul0).resolve_left hgn.ne'
      exact sq_eq_zero_iff.mp hsq
    dsimp [α, spAlpha]
    rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall hαu0),
      intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall hαφ0)]
    simp
  exact hα_zero

set_option maxHeartbeats 800000 in
/-- **Lemma 3.1 on `S²`** (pp. 8 & 11): every non-zero homogeneous harmonic polynomial
`P ∈ ℂ[x, y, z]` of degree `j ≥ 1` vanishes at some point `n₀ ∈ S²`. -/
theorem lemma_3_1_zero_locus_sphere
    (j : ℕ) (hj : 1 ≤ j)
    (P : MvPolynomial (Fin 3) ℂ)
    (hhom : P.IsHomogeneous j)
    (hharm : mvLaplacian3 P = 0)
    (hnz : P ≠ 0) :
    ∃ n0 : Sphere2, MvPolynomial.eval (fun i ↦ (n0.1 i : ℂ)) P = 0 := by
  by_contra hno
  push Not at hno
  obtain ⟨hpolar, hα_per⟩ := sp_step1_2 j P hhom hno
  obtain ⟨hα_deriv_u, Mα, hMα_nn, hα_bound⟩ := sp_step3_4 j P hhom hno hpolar
  obtain ⟨hflux_deriv, hphi_deriv⟩ := sp_step5a_derivs j hj P hhom hharm hno hα_deriv_u
  have hα_zero := sp_step5b_ibp j hj P hhom hno hα_per Mα hMα_nn hα_bound hflux_deriv hphi_deriv
  let g := spG P
  have hg_ne : ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ φ : ℝ, g u φ ≠ 0 := by
    intro u hu φ
    have hclamp : max (-1 : ℝ) (min 1 u) = u := by rw [min_eq_right hu.2, max_eq_right hu.1]
    have hpt : (fun i ↦ ((spherePtS2 u φ).1 i : ℂ)) = spherePtC u φ := by
      ext i; fin_cases i <;> simp [spherePtS2, spherePtVec, spherePtC, mkVec3, hclamp]
    have := hno (spherePtS2 u φ)
    rwa [hpt] at this
  have hg_cont : Continuous (Function.uncurry g) := continuous_eval_spherePtC P
  obtain ⟨pMin, hpMin_mem, hpMin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
    (s := Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi))
    ⟨(0, 0), ⟨by norm_num, by norm_num⟩, ⟨le_rfl, by positivity⟩⟩
    hg_cont.norm.continuousOn
  set m : ℝ := ‖g pMin.1 pMin.2‖
  have hm_pos : 0 < m := norm_pos_iff.mpr (hg_ne pMin.1 hpMin_mem.1 pMin.2)
  have hg_ge_m : ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), m ≤ ‖g u φ‖ :=
    fun u hu φ hφ ↦ hpMin ⟨hu, hφ⟩
  have hint0 := sphere_harmonic_integral_zero hj hhom hharm
  set c0 : ℂ := g 0 0 / (‖g 0 0‖ : ℂ)
  have hc0_ne : c0 ≠ 0 :=
    div_ne_zero (hg_ne 0 ⟨by norm_num, by norm_num⟩ 0)
      (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hg_ne 0 ⟨by norm_num, by norm_num⟩ 0)))
  have hg_const_phase : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      g u φ = c0 * (‖g u φ‖ : ℂ) := by
    intro u hu φ hφ
    have hp := hpolar u hu φ
    rw [hα_zero u hu φ hφ, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at hp
    have hnn : (‖g u φ‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hg_ne u ⟨hu.1.le, hu.2.le⟩ φ))
    exact (div_eq_iff hnn).mp hp
  have houter_cont : Continuous (fun u : ℝ ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi), ‖g u φ‖) := by
    rw [Metric.continuous_iff]
    intro u0 ε hε
    have huc : UniformContinuousOn (fun p : ℝ × ℝ ↦ ‖g p.1 p.2‖)
        (Set.Icc (u0 - 1) (u0 + 1) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
      (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hg_cont.norm.continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / (2 * Real.pi + 1)) (by positivity)
    refine ⟨min δ 1, lt_min hδ_pos zero_lt_one, fun u hu ↦ ?_⟩
    rw [Real.dist_eq] at hu ⊢
    have hu_mem : u ∈ Set.Icc (u0 - 1) (u0 + 1) := by
      have := abs_lt.mp (lt_of_lt_of_le hu (min_le_right _ _)); constructor <;> linarith
    have hi1 := (hg_cont.norm.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 (2 * Real.pi)
    have hi2 := (hg_cont.norm.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 (2 * Real.pi)
    rw [← intervalIntegral.integral_sub hi1 hi2]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2 * Real.pi)
      (C := ε / (2 * Real.pi + 1)) (f := fun φ ↦ ‖g u φ‖ - ‖g u0 φ‖) fun φ hφ ↦ ?_
    · rw [Real.norm_eq_abs, sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hle
      have : ε / (2 * Real.pi + 1) * (2 * Real.pi) < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
      linarith
    · rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hφ
      have hd : dist (u, φ) (u0, φ) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
        exact lt_of_lt_of_le hu (min_le_left _ _)
      simpa [Real.dist_eq, Real.norm_eq_abs] using
        (hδ (u, φ) ⟨hu_mem, ⟨hφ.1.le, hφ.2⟩⟩ (u0, φ) ⟨⟨by linarith, by linarith⟩, ⟨hφ.1.le, hφ.2⟩⟩ hd).le
  have hint_eq : ∫ u in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), g u φ =
      c0 * ((∫ u in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), ‖g u φ‖ : ℝ) : ℂ) := by
    have hinner : ∀ u ∈ Set.Ioo (-1 : ℝ) 1,
        ∫ φ in (0 : ℝ)..(2 * Real.pi), g u φ =
          c0 * ((∫ φ in (0 : ℝ)..(2 * Real.pi), ‖g u φ‖ : ℝ) : ℂ) := by
      intro u hu
      rw [intervalIntegral.integral_congr (g := fun φ ↦ c0 * (‖g u φ‖ : ℂ)) fun φ hφ ↦ by
        rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hφ
        exact hg_const_phase u hu φ hφ]
      rw [intervalIntegral.integral_const_mul]
      have hcomm := Complex.ofRealCLM.intervalIntegral_comp_comm
        ((hg_cont.norm.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * Real.pi))
      simpa [Complex.ofRealCLM_apply] using congr_arg (c0 * ·) hcomm
    have houter_ae : ∀ᵐ u ∂MeasureTheory.volume, u ∈ Set.uIoc (-1 : ℝ) 1 →
        ∫ φ in (0 : ℝ)..(2 * Real.pi), g u φ =
          c0 * ((∫ φ in (0 : ℝ)..(2 * Real.pi), ‖g u φ‖ : ℝ) : ℂ) := by
      filter_upwards [MeasureTheory.ae_iff.mpr (show MeasureTheory.volume ({1} : Set ℝ) = 0 by simp)] with u hu hmem
      rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hmem
      exact hinner u ⟨hmem.1, lt_of_le_of_ne hmem.2 hu⟩
    rw [intervalIntegral.integral_congr_ae houter_ae, intervalIntegral.integral_const_mul]
    have hcomm := Complex.ofRealCLM.intervalIntegral_comp_comm
      (houter_cont.intervalIntegrable (μ := MeasureTheory.volume) (-1) 1)
    simpa [Complex.ofRealCLM_apply] using congr_arg (c0 * ·) hcomm
  rw [hint_eq] at hint0
  have hint_real0 : ∫ u in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), ‖g u φ‖ = 0 :=
    Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hint0).resolve_left hc0_ne)
  have hint_pos : 4 * Real.pi * m ≤ ∫ u in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), ‖g u φ‖ := by
    have hinner : ∀ u ∈ Set.Icc (-1 : ℝ) 1,
        2 * Real.pi * m ≤ ∫ φ in (0 : ℝ)..(2 * Real.pi), ‖g u φ‖ := by
      intro u hu
      have hconst := intervalIntegral.integral_const (a := (0 : ℝ)) (b := 2 * Real.pi) m
      rw [sub_zero, smul_eq_mul] at hconst; rw [← hconst]
      exact intervalIntegral.integral_mono_on (by positivity) (continuous_const.intervalIntegrable _ _)
        ((hg_cont.norm.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
        fun φ hφ ↦ hg_ge_m u hu φ hφ
    have hconst := intervalIntegral.integral_const (a := (-1 : ℝ)) (b := 1) (2 * Real.pi * m)
    rw [smul_eq_mul] at hconst
    have hle := intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
      (continuous_const.intervalIntegrable _ _)
      (houter_cont.intervalIntegrable (-1) 1) hinner
    linarith
  have h4pim_pos : 0 < 4 * Real.pi * m := by positivity
  linarith

end Hudson
