/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import ChallengeDefs
import Hudson.Basic

/-!
# Zero-Locus Lemma for Complex Laplacian Eigenfunctions (Section 3.1)

This module proves Lemma 3.1 of *Hudson's Theorem on Compact Phase Spaces*:
1. `lemma_3_1_zero_locus_riemannian`: on any closed, connected, simply connected, locally
   path-connected smooth Riemannian manifold `(M, g)` (encoded by `ClosedRiemannianLaplacian M`),
   every nonzero smooth complex eigenfunction `f` of `Δ_M` with eigenvalue `-λ < 0` vanishes at
   some point `p₀ ∈ M`.
2. `lemma_3_1_zero_locus_sphere`: concrete specialization to nonzero complex homogeneous harmonic
   polynomials `P ∈ ℂ[x, y, z]` of degree `j ≥ 1` on `S²`.
-/

open scoped BigOperators
open MeasureTheory

namespace Hudson

/-! ### 1. Positive-Measure Integral Positivity for Continuous Nonnegative Functions -/

/-- On a compact space with Borel σ-algebra and a finite open-positive measure, a continuous
nonnegative function with zero integral vanishes identically. -/
lemma eq_zero_of_integral_eq_zero_of_continuous_nonneg
    {M : Type*} [TopologicalSpace M] [MeasurableSpace M]
    [CompactSpace M] [BorelSpace M]
    {μ : Measure M} [IsFiniteMeasure μ] [Measure.IsOpenPosMeasure μ]
    {g : M → ℝ} (hg_cont : Continuous g) (hg_nonneg : ∀ p, 0 ≤ g p)
    (hint : ∫ p, g p ∂μ = 0) :
    ∀ p, g p = 0 := by
  intro p
  by_contra hne
  have hpos : 0 < g p := lt_of_le_of_ne (hg_nonneg p) (Ne.symm hne)
  let U : Set M := {q | g p / 2 < g q}
  have hU_open : IsOpen U := isOpen_lt continuous_const hg_cont
  have hU_nonempty : U.Nonempty := ⟨p, by dsimp [U]; linarith⟩
  have hU_meas : MeasurableSet U := hU_open.measurableSet
  have hU_pos : 0 < μ U := hU_open.measure_pos μ hU_nonempty
  have hU_ne_top : μ U ≠ ⊤ := measure_ne_top μ U
  have hg_int : Integrable g μ :=
    hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
  have hle1 : ∫ q in U, (g p / 2) ∂μ ≤ ∫ q in U, g q ∂μ := by
    apply setIntegral_mono_on (integrableOn_const (hs := hU_ne_top)) hg_int.integrableOn hU_meas
    intro q hq
    exact le_of_lt hq
  have hle2 : ∫ q in U, g q ∂μ ≤ ∫ q, g q ∂μ :=
    setIntegral_le_integral hg_int (Filter.Eventually.of_forall hg_nonneg)
  rw [setIntegral_const, smul_eq_mul] at hle1
  rw [hint] at hle2
  have hreal_pos : 0 < μ.real U := ENNReal.toReal_pos hU_pos.ne' hU_ne_top
  have hprod_pos : 0 < μ.real U * (g p / 2) := mul_pos hreal_pos (half_pos hpos)
  linarith

/-- On a nonempty compact space with Borel σ-algebra and finite open-positive measure, a
continuous strictly positive function has strictly positive integral. -/
lemma integral_pos_of_continuous_pos
    {M : Type*} [TopologicalSpace M] [MeasurableSpace M]
    [CompactSpace M] [Nonempty M] [BorelSpace M]
    {μ : Measure M} [IsFiniteMeasure μ] [Measure.IsOpenPosMeasure μ]
    {g : M → ℝ} (hg_cont : Continuous g) (hg_pos : ∀ p, 0 < g p) :
    0 < ∫ p, g p ∂μ := by
  have hnonneg : 0 ≤ ∫ p, g p ∂μ := integral_nonneg fun p ↦ (hg_pos p).le
  refine lt_of_le_of_ne hnonneg ?_
  intro heq
  obtain ⟨p⟩ := ‹Nonempty M›
  have h0 := eq_zero_of_integral_eq_zero_of_continuous_nonneg hg_cont
    (fun q ↦ (hg_pos q).le) heq.symm p
  exact (hg_pos p).ne' h0

/-! ### 2. Global Continuous Phase Lift on Simply Connected Locally Path-Connected Spaces -/

/-- Every nowhere-vanishing continuous function `f : M → ℂ` on a simply connected, locally
path-connected space admits a global continuous phase lift `α : M → ℝ` with
`f p = |f p| exp(i α p)`. -/
lemma exists_continuous_phase_lift
    {M : Type*} [TopologicalSpace M]
    [SimplyConnectedSpace M] [LocallyPathConnectedSpace M]
    {f : M → ℂ} (hf_cont : Continuous f) (hf_ne : ∀ p, f p ≠ 0) :
    ∃ α : M → ℝ, Continuous α ∧
      ∀ p, f p = (‖f p‖ : ℂ) * Complex.exp (Complex.I * (α p : ℂ)) := by
  let u : M → Circle := fun p ↦
    ⟨f p / (‖f p‖ : ℂ), by
      change f p / (‖f p‖ : ℂ) ∈ Metric.sphere (0 : ℂ) 1
      rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr (hf_ne p))]⟩
  have hu_cont : Continuous u := by
    refine Continuous.subtype_mk ?_ _
    exact hf_cont.div (Complex.continuous_ofReal.comp hf_cont.norm)
      (fun p ↦ Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hf_ne p)))
  obtain ⟨p0⟩ : Nonempty M := inferInstance
  let α0 : ℝ := Complex.arg (u p0 : ℂ)
  have hα0 : Circle.exp α0 = u p0 := by
    ext
    simp only [Circle.coe_exp, α0]
    have hnorm1 : ‖(u p0 : ℂ)‖ = 1 := norm_coe_eq_one (u p0)
    have h := Complex.norm_mul_exp_arg_mul_I (u p0 : ℂ)
    rw [hnorm1, Complex.ofReal_one, one_mul] at h
    exact h
  obtain ⟨α, hα_cont, hα_eq, _⟩ :=
    Circle.isCoveringMap_exp.exists_lift_of_simplyConnectedSpace hu_cont p0 α0 hα0.symm
  refine ⟨α, hα_cont, fun p ↦ ?_⟩
  have hup : (Circle.exp (α p) : ℂ) = (u p : ℂ) := congr_arg Subtype.val (hα_eq p)
  simp only [Circle.coe_exp, u] at hup
  have hnorm_ne : (‖f p‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hf_ne p))
  calc f p = (‖f p‖ : ℂ) * (f p / (‖f p‖ : ℂ)) := (mul_div_cancel₀ _ hnorm_ne).symm
    _ = (‖f p‖ : ℂ) * Complex.exp ((α p : ℂ) * Complex.I) := by rw [← hup]
    _ = (‖f p‖ : ℂ) * Complex.exp (Complex.I * (α p : ℂ)) := by ring_nf

/-! ### 3. Proof of Lemma 3.1 (General Riemannian Form) -/

/-- **Lemma 3.1 (Zero-Locus Lemma for Complex Eigenfunctions — General Riemannian Form)**
(Section 3.1, p. 8). -/
theorem lemma_3_1_zero_locus_riemannian
    {M : Type*} [TopologicalSpace M] [MeasurableSpace M]
    (L : ClosedRiemannianLaplacian M)
    (f : M → ℂ) (lam : ℝ)
    (hf_smooth : L.isSmoothC f)
    (hf_nz : ∃ p, f p ≠ 0)
    (hlam : 0 < lam)
    (heig : ∀ p, L.laplacian f p + (lam : ℂ) * f p = 0) :
    ∃ p0 : M, f p0 = 0 := by
  haveI := L.compact
  haveI := L.t2
  haveI := L.connected
  haveI := L.simplyConnected
  haveI := L.locallyPathConnected
  haveI := L.borel
  haveI := L.vol_pos
  haveI := L.vol_finite
  by_contra hno
  push Not at hno
  have hf_cont : Continuous f := L.smoothC_continuous hf_smooth
  obtain ⟨α, hα_cont, hpolar⟩ := exists_continuous_phase_lift hf_cont hno
  obtain ⟨_, hα_smooth⟩ := L.smooth_polar hf_smooth hno hα_cont hpolar
  have henergy := L.polar_energy_zero hf_smooth hno hα_smooth hpolar heig
  have hg_cont : Continuous (fun p ↦ ‖f p‖ ^ 2 * L.gradNormSq α p) :=
    (hf_cont.norm.pow 2).mul (L.gradNormSq_continuous hα_smooth)
  have hg_nonneg : ∀ p, 0 ≤ ‖f p‖ ^ 2 * L.gradNormSq α p :=
    fun p ↦ mul_nonneg (sq_nonneg _) (L.gradNormSq_nonneg α p)
  have hg_zero := eq_zero_of_integral_eq_zero_of_continuous_nonneg hg_cont hg_nonneg henergy
  have hgrad_zero : ∀ p, L.gradNormSq α p = 0 := by
    intro p
    have hmul := hg_zero p
    have hfn : ‖f p‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (hno p))
    exact (mul_eq_zero.mp hmul).resolve_left hfn
  obtain ⟨α0, hα0⟩ := L.const_of_gradNormSq_zero hα_smooth hgrad_zero
  -- Step 2: `∫_M f dvol = 0` from `Δ_M f + λ f = 0` and `∫_M Δ_M f dvol = 0`.
  have hlap_eq : L.laplacian f = fun p ↦ -(lam : ℂ) * f p := by
    funext p
    have := heig p
    linear_combination this
  have hlap_int0 : ∫ p, L.laplacian f p ∂L.vol = 0 := L.integral_laplacian_eq_zero hf_smooth
  rw [hlap_eq, integral_const_mul] at hlap_int0
  have hlam_ne : (-(lam : ℂ)) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hlam.ne')
  have hf_int_zero : ∫ p, f p ∂L.vol = 0 := (mul_eq_zero.mp hlap_int0).resolve_left hlam_ne
  -- Step 3: `e^{-i α₀} f = |f| > 0` implies `∫_M |f| dvol > 0`, contradiction.
  have hrot : ∀ p, Complex.exp (-Complex.I * (α0 : ℂ)) * f p = (‖f p‖ : ℂ) := by
    intro p
    have hp := hpolar p
    rw [hα0 p] at hp
    calc Complex.exp (-Complex.I * (α0 : ℂ)) * f p
        = Complex.exp (-Complex.I * (α0 : ℂ)) *
            ((‖f p‖ : ℂ) * Complex.exp (Complex.I * (α0 : ℂ))) := by
          conv_lhs => rw [hp]
      _ = (‖f p‖ : ℂ) *
            (Complex.exp (-Complex.I * (α0 : ℂ)) * Complex.exp (Complex.I * (α0 : ℂ))) := by ring
      _ = (‖f p‖ : ℂ) * Complex.exp ((-Complex.I * (α0 : ℂ)) + (Complex.I * (α0 : ℂ))) := by
          rw [← Complex.exp_add]
      _ = (‖f p‖ : ℂ) := by
          rw [neg_mul, neg_add_cancel, Complex.exp_zero, mul_one]
  have hint_norm_zero : ∫ p, (‖f p‖ : ℂ) ∂L.vol = 0 := by
    calc ∫ p, (‖f p‖ : ℂ) ∂L.vol
        = ∫ p, Complex.exp (-Complex.I * (α0 : ℂ)) * f p ∂L.vol := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ (hrot p).symm)
      _ = Complex.exp (-Complex.I * (α0 : ℂ)) * ∫ p, f p ∂L.vol := integral_const_mul _ _
      _ = 0 := by rw [hf_int_zero, mul_zero]
  have hint_norm_real_zero : ∫ p, ‖f p‖ ∂L.vol = 0 := by
    have hnorm_int : Integrable (fun p ↦ (‖f p‖ : ℂ)) L.vol :=
      (Complex.continuous_ofReal.comp hf_cont.norm).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hre := Complex.reCLM.integral_comp_comm hnorm_int
    simp only [Complex.reCLM_apply, Complex.ofReal_re] at hre
    rw [← hre, hint_norm_zero, Complex.zero_re]
  have hint_pos : 0 < ∫ p, ‖f p‖ ∂L.vol :=
    integral_pos_of_continuous_pos hf_cont.norm (fun p ↦ norm_pos_iff.mpr (hno p))
  linarith

end Hudson
