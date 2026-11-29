/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import ChallengeDefs
import Hudson.Basic
import Hudson.RotHelpers
import Hudson.HarmonicBounds
import Hudson.SphericalNikolskii
import Hudson.SphereIntegral
import Hudson.PiRotationOrthog
import Hudson.SphericalHudson

/-!
# Quantitative Wigner Negativity Bounds & Mixed-State Purity Threshold
(Theorem 1.2 & Corollary 5.3, Section 5.2)

Proves:
- `theorem_1_2_quantitative_wigner_negativity` (Eqs. 1.2–1.3, pp. 3 & 16)
- `corollary_5_3_mixed_state_purity_threshold` (Eq. 5.7, p. 17)
-/

open scoped Matrix ComplexConjugate BigOperators ComplexOrder
open MvPolynomial

namespace Hudson

/-! ### 1. Helper Lemmas for Sphere Integrals and Great Circles -/

lemma sphereNormIntegral_const (c : ℝ) : sphereNormIntegral (fun _ ↦ c) = c := by
  unfold sphereNormIntegral
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]; ring

lemma sphereMuIntegral_const (twoJ : ℕ) (c : ℝ) :
    sphereMuIntegral twoJ (fun _ ↦ c) = ((twoJ : ℝ) + 1) * c := by
  unfold sphereMuIntegral
  rw [sphereNormIntegral_const]

lemma sphereNormIntegral_mono {F G : Sphere2 → ℝ} (hF : Continuous F) (hG : Continuous G)
    (hle : ∀ n, F n ≤ G n) :
    sphereNormIntegral F ≤ sphereNormIntegral G := by
  unfold sphereNormIntegral
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hpt : ∀ H : Sphere2 → ℝ, Continuous H → Continuous (fun p : ℝ × ℝ ↦ H (spherePtS2 p.1 p.2)) := by
    intro H hH
    refine hH.comp (Continuous.subtype_mk ?_ _)
    unfold spherePtVec mkVec3
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact (Real.continuous_sqrt.comp (continuous_const.sub
        (((continuous_const.max (continuous_const.min continuous_fst)).pow 2)))).mul
        (Real.continuous_cos.comp continuous_snd)
    · exact (Real.continuous_sqrt.comp (continuous_const.sub
        (((continuous_const.max (continuous_const.min continuous_fst)).pow 2)))).mul
        (Real.continuous_sin.comp continuous_snd)
    · exact continuous_const.max (continuous_const.min continuous_fst)
  have hFpt := hpt F hF
  have hGpt := hpt G hG
  have hFc : Continuous (fun u ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi), F (spherePtS2 u φ)) :=
    continuous_intervalIntegral_of_continuous (by positivity : (0 : ℝ) ≤ 2 * Real.pi) hFpt
  have hGc : Continuous (fun u ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi), G (spherePtS2 u φ)) :=
    continuous_intervalIntegral_of_continuous (by positivity : (0 : ℝ) ≤ 2 * Real.pi) hGpt
  refine intervalIntegral.integral_mono_on (by norm_num)
    (hFc.intervalIntegrable (μ := MeasureTheory.volume) (-1) 1)
    (hGc.intervalIntegrable (μ := MeasureTheory.volume) (-1) 1)
    fun u _ ↦ ?_
  have hFu : Continuous (fun φ ↦ F (spherePtS2 u φ)) := hFpt.comp (continuous_const.prodMk continuous_id)
  have hGu : Continuous (fun φ ↦ G (spherePtS2 u φ)) := hGpt.comp (continuous_const.prodMk continuous_id)
  exact intervalIntegral.integral_mono_on (by positivity)
    (hFu.intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * Real.pi))
    (hGu.intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * Real.pi))
    fun φ _ ↦ hle (spherePtS2 u φ)

lemma sphereMuIntegral_mono {twoJ : ℕ} {F G : Sphere2 → ℝ} (hF : Continuous F) (hG : Continuous G)
    (hle : ∀ n, F n ≤ G n) :
    sphereMuIntegral twoJ F ≤ sphereMuIntegral twoJ G := by
  unfold sphereMuIntegral
  exact mul_le_mul_of_nonneg_left (sphereNormIntegral_mono hF hG hle) (by positivity)

lemma sphereMuIntegral_add {twoJ : ℕ} {F G : Sphere2 → ℝ} (hF : Continuous F) (hG : Continuous G) :
    sphereMuIntegral twoJ (fun n ↦ F n + G n) = sphereMuIntegral twoJ F + sphereMuIntegral twoJ G := by
  unfold sphereMuIntegral sphereNormIntegral
  have hpt : ∀ H : Sphere2 → ℝ, Continuous H → Continuous (fun p : ℝ × ℝ ↦ H (spherePtS2 p.1 p.2)) := by
    intro H hH
    refine hH.comp (Continuous.subtype_mk ?_ _)
    unfold spherePtVec mkVec3
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact (Real.continuous_sqrt.comp (continuous_const.sub
        (((continuous_const.max (continuous_const.min continuous_fst)).pow 2)))).mul
        (Real.continuous_cos.comp continuous_snd)
    · exact (Real.continuous_sqrt.comp (continuous_const.sub
        (((continuous_const.max (continuous_const.min continuous_fst)).pow 2)))).mul
        (Real.continuous_sin.comp continuous_snd)
    · exact continuous_const.max (continuous_const.min continuous_fst)
  have hFpt := hpt F hF
  have hGpt := hpt G hG
  have hFc : Continuous (fun u ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi), F (spherePtS2 u φ)) :=
    continuous_intervalIntegral_of_continuous (by positivity : (0 : ℝ) ≤ 2 * Real.pi) hFpt
  have hGc : Continuous (fun u ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi), G (spherePtS2 u φ)) :=
    continuous_intervalIntegral_of_continuous (by positivity : (0 : ℝ) ≤ 2 * Real.pi) hGpt
  have hinner : ∀ u : ℝ,
      ∫ φ in (0 : ℝ)..(2 * Real.pi), (F (spherePtS2 u φ) + G (spherePtS2 u φ)) =
        (∫ φ in (0 : ℝ)..(2 * Real.pi), F (spherePtS2 u φ)) +
        (∫ φ in (0 : ℝ)..(2 * Real.pi), G (spherePtS2 u φ)) := fun u ↦ by
    have hFu : Continuous (fun φ ↦ F (spherePtS2 u φ)) := hFpt.comp (continuous_const.prodMk continuous_id)
    have hGu : Continuous (fun φ ↦ G (spherePtS2 u φ)) := hGpt.comp (continuous_const.prodMk continuous_id)
    exact intervalIntegral.integral_add
      (hFu.intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * Real.pi))
      (hGu.intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * Real.pi))
  simp_rw [hinner]
  rw [intervalIntegral.integral_add
    (hFc.intervalIntegrable (μ := MeasureTheory.volume) (-1) 1)
    (hGc.intervalIntegrable (μ := MeasureTheory.volume) (-1) 1)]
  ring

lemma sphereMuIntegral_const_mul {twoJ : ℕ} (c : ℝ) (F : Sphere2 → ℝ) :
    sphereMuIntegral twoJ (fun n ↦ c * F n) = c * sphereMuIntegral twoJ F := by
  unfold sphereMuIntegral sphereNormIntegral
  simp_rw [intervalIntegral.integral_const_mul]
  ring

lemma sphereMuIntegral_sub {twoJ : ℕ} {F G : Sphere2 → ℝ} (hF : Continuous F) (hG : Continuous G) :
    sphereMuIntegral twoJ (fun n ↦ F n - G n) = sphereMuIntegral twoJ F - sphereMuIntegral twoJ G := by
  have hGn : Continuous (fun n ↦ -G n) := hG.neg
  have h := sphereMuIntegral_add (twoJ := twoJ) hF hGn
  have hneg : sphereMuIntegral twoJ (fun n ↦ -G n) = -sphereMuIntegral twoJ G := by
    have := sphereMuIntegral_const_mul (twoJ := twoJ) (-1) G
    simpa using this
  have hsub : (fun n ↦ F n - G n) = fun n ↦ F n + (-G n) := by funext n; ring
  rw [hsub, h, hneg]; ring

lemma isSphericalPoly_mul {M1 M2 : ℕ} {F1 F2 : Sphere2 → ℂ}
    (h1 : IsSphericalPoly M1 F1) (h2 : IsSphericalPoly M2 F2) :
    IsSphericalPoly (M1 + M2) (fun n ↦ F1 n * F2 n) := by
  obtain ⟨P1, hdeg1, hP1⟩ := h1
  obtain ⟨P2, hdeg2, hP2⟩ := h2
  refine ⟨P1 * P2, (MvPolynomial.totalDegree_mul P1 P2).trans (Nat.add_le_add hdeg1 hdeg2), fun n ↦ ?_⟩
  dsimp only
  rw [map_mul, hP1 n, hP2 n]

lemma exists_greatCircle_connecting (n1 n2 : Sphere2) :
    ∃ (u : Sphere2) (t2 : ℝ), dot3 n1.1 u.1 = 0 ∧
      n2.1 = Real.cos t2 • n1.1 + Real.sin t2 • u.1 := by
  let c : ℝ := dot3 n2.1 n1.1
  let w : Vec3 := n2.1 - c • n1.1
  have hn1_sq : dot3 n1.1 n1.1 = 1 := by
    have := norm_sq_vec3 n1.1; rw [n1.2, one_pow] at this; unfold dot3; linarith
  have hn2_sq : dot3 n2.1 n2.1 = 1 := by
    have := norm_sq_vec3 n2.1; rw [n2.2, one_pow] at this; unfold dot3; linarith
  have hw_orth : dot3 n1.1 w = 0 := by
    have hc : c = n2.1 0 * n1.1 0 + n2.1 1 * n1.1 1 + n2.1 2 * n1.1 2 := rfl
    unfold w dot3 at *
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination -c * hn1_sq - hc
  have hw_sq : ‖w‖ ^ 2 = 1 - c ^ 2 := by
    have hc : c = n2.1 0 * n1.1 0 + n2.1 1 * n1.1 1 + n2.1 2 * n1.1 2 := rfl
    rw [norm_sq_vec3]; unfold w dot3 at *
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination hn2_sq + c ^ 2 * hn1_sq + 2 * c * hc
  by_cases hw0 : ‖w‖ = 0
  · obtain ⟨b, θ, hbz⟩ := exists_rodrigues_ez_eq n1
    let u : Sphere2 := ⟨rodriguesVec b θ exS2.1, norm_rodriguesVec b θ exS2⟩
    have hu_orth : dot3 n1.1 u.1 = 0 := by
      rw [← hbz, rodriguesVec_dot3]; unfold dot3 ezS2 exS2 mkVec3; norm_num
    have hw_zero : w = 0 := norm_eq_zero.mp hw0
    have hc2 : c ^ 2 = 1 := by nlinarith
    rcases sq_eq_one_iff.mp hc2 with hc1 | hcm1
    · refine ⟨u, 0, hu_orth, ?_⟩
      simp only [Real.cos_zero, one_smul, Real.sin_zero, zero_smul, add_zero]
      have h0 : n2.1 - n1.1 = 0 := by simpa [w, hc1] using hw_zero
      exact sub_eq_zero.mp h0
    · refine ⟨u, Real.pi, hu_orth, ?_⟩
      simp only [Real.cos_pi, Real.sin_pi, zero_smul, add_zero, neg_smul, one_smul]
      have h0 : n2.1 + n1.1 = 0 := by simpa [w, hcm1] using hw_zero
      exact eq_neg_of_add_eq_zero_left h0
  · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
    let u : Sphere2 := ⟨‖w‖⁻¹ • w, by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hw_pos, inv_mul_cancel₀ hw_pos.ne']⟩
    have hu_orth : dot3 n1.1 u.1 = 0 := by
      unfold u dot3 at *
      simp only [PiLp.smul_apply, smul_eq_mul]
      linear_combination ‖w‖⁻¹ * hw_orth
    have hc_le : c ≤ 1 := by nlinarith [sq_nonneg ‖w‖]
    have hc_ge : -1 ≤ c := by nlinarith [sq_nonneg ‖w‖]
    refine ⟨u, Real.arccos c, hu_orth, ?_⟩
    rw [Real.cos_arccos hc_ge hc_le, Real.sin_arccos]
    have hsqrt : Real.sqrt (1 - c ^ 2) = ‖w‖ := by
      rw [← hw_sq, Real.sqrt_sq hw_pos.le]
    rw [hsqrt]
    ext i
    simp only [u, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [mul_inv_cancel_left₀ hw_pos.ne']
    simp only [w, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring

/-! ### 2. Proof of Theorem 1.2 (Quantitative Wigner Negativity Bounds) -/

/-- **Theorem 1.2 (Quantitative Wigner Negativity Bounds)** (Section 1, Eqs. 1.2–1.3;
Section 5.2, p. 16). -/
theorem theorem_1_2_quantitative_wigner_negativity
    (twoJ : ℕ) (htwoJ : 0 < twoJ)
    (Δ : Sphere2 → SpinOp twoJ) (hΔ : IsSphericalSWKernel twoJ Δ)
    (ψ : SpinHilbert twoJ) (hψ : ‖ψ‖ = 1) :
    wignerNegativity Δ ψ ≥ negativityLB twoJ ∧
    ∃ n : Sphere2, -wignerPureReal Δ ψ n ≥ pointwiseNegLB twoJ := by
  let f : Sphere2 → ℝ := wignerPureReal Δ ψ
  have hf_cont : Continuous f := wignerFn_rankOneProj_continuous hΔ ψ
  have hW_real : ∀ n : Sphere2, wignerFn Δ (rankOneProj ψ) n = (f n : ℂ) := fun n ↦ by
    rw [wignerFn_rankOneProj_eq_expectVal]
    exact expectVal_hermitian_eq_re (hΔ.hermitian n) ψ
  -- Step 1: Proposition 3.3 produces `a0 ∈ S²` with `⟨ψ | spinPiRot a0 | ψ⟩ = 0`.
  obtain ⟨a0, ha0⟩ := proposition_3_3_universal_pi_rotation_orthogonality twoJ htwoJ ψ hψ
  let U : SpinOp twoJ := spinPiRot twoJ a0
  let φ : SpinHilbert twoJ := WithLp.toLp 2 (fun r ↦ ∑ c, U r c * ψ c)
  let O : Sphere2 → Sphere2 := rodriguesS2 a0 (-Real.pi)
  have hO_cont : Continuous O := continuous_rodriguesS2 a0 (-Real.pi)
  have hO_inv : ∀ n : Sphere2, O (O n) = n := fun n ↦ by
    ext i; dsimp [O, rodriguesS2]
    have h1 := rodriguesVec_add a0 (-Real.pi) (-Real.pi) n.1
    have h2 : (-Real.pi) + (-Real.pi) = -(2 * Real.pi) := by ring
    rw [h2] at h1
    have h2pi : rodriguesVec a0 (-(2 * Real.pi)) n.1 = n.1 := by
      unfold rodriguesVec; simp [Real.cos_neg, Real.sin_neg, Real.cos_two_pi, Real.sin_two_pi]
    rw [h2pi] at h1
    exact congr_fun (congr_arg WithLp.ofLp h1) i
  -- `rankOneProj φ = U * rankOneProj ψ * Uᴴ` and `Tr(|ψ⟩⟨ψ| |φ⟩⟨φ|) = 0`.
  have hPφ_eq : rankOneProj φ = U * rankOneProj ψ * Uᴴ := by
    ext r c
    simp only [rankOneProj, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, φ]
    simp only [Finset.sum_mul, Finset.mul_sum, star_sum, star_mul']
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have hWφ_eq : ∀ n : Sphere2, wignerFn Δ (rankOneProj φ) n = (f (O n) : ℂ) := by
    intro n
    rw [← hW_real (O n)]
    unfold wignerFn
    rw [hPφ_eq]
    have hcov := hΔ.covariant a0 (-Real.pi) n
    have hrot_neg : spinRot twoJ a0.1 (-Real.pi) = Uᴴ := spinRot_neg_eq_conjTranspose twoJ a0.1 Real.pi
    rw [hrot_neg, Matrix.conjTranspose_conjTranspose] at hcov
    calc (U * rankOneProj ψ * Uᴴ * Δ n).trace
        = (U * (rankOneProj ψ * (Uᴴ * Δ n))).trace := by simp [Matrix.mul_assoc]
      _ = (rankOneProj ψ * (Uᴴ * Δ n) * U).trace := Matrix.trace_mul_comm _ _
      _ = (rankOneProj ψ * (Uᴴ * Δ n * U)).trace := by simp [Matrix.mul_assoc]
      _ = (rankOneProj ψ * Δ (O n)).trace := by rw [hcov]
  have htr0 : (rankOneProj ψ * rankOneProj φ).trace = 0 := by
    unfold Matrix.trace Matrix.diag
    have hfactor : ∀ r, (rankOneProj ψ * rankOneProj φ) r r =
        (ψ r * star (φ r)) * (∑ c, star (ψ c) * φ c) := fun r ↦ by
      simp only [Matrix.mul_apply, rankOneProj, Matrix.of_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ by ring
    simp_rw [hfactor]
    rw [← Finset.sum_mul]
    have hinner0 : ∑ c, star (ψ c) * φ c = 0 := by
      have heq : ∑ c, star (ψ c) * φ c = expectVal U ψ := by
        unfold expectVal φ
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ by ring
      rw [heq]; exact ha0
    rw [hinner0, mul_zero]
  have hint_prod_zero : sphereMuIntegral twoJ (fun n ↦ f n * f (O n)) = 0 := by
    have htr := hΔ.tracial (rankOneProj ψ) (rankOneProj φ)
    rw [htr0] at htr
    have hfn : (fun n ↦ wignerFn Δ (rankOneProj ψ) n * wignerFn Δ (rankOneProj φ) n) =
        fun n ↦ ((f n * f (O n) : ℝ) : ℂ) := by
      funext n; rw [hW_real n, hWφ_eq n, Complex.ofReal_mul]
    have hc_prod : Continuous (fun n ↦ f n * f (O n)) := hf_cont.mul (hf_cont.comp hO_cont)
    rw [hfn, sphereMuIntegralC_ofReal twoJ _ hc_prod] at htr
    exact Complex.ofReal_eq_zero.mp htr
  -- Step 2: `Tr((|ψ⟩⟨ψ|)²) = 1` gives `M_f ≥ 1 / √(twoJ + 1)`.
  have htr_self : (rankOneProj ψ * rankOneProj ψ).trace = 1 := by
    have hnorm_sq : ∑ c : Fin (twoJ + 1), star (ψ c) * ψ c = 1 := by
      have hsq : ‖ψ‖ ^ 2 = 1 := by rw [hψ, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hsq
      have hre : (∑ c : Fin (twoJ + 1), star (ψ c) * ψ c) =
          ((∑ c : Fin (twoJ + 1), ‖ψ c‖ ^ 2 : ℝ) : ℂ) := by
        push_cast; refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [hre, hsq, Complex.ofReal_one]
    unfold Matrix.trace Matrix.diag
    have hfac : ∀ r, (rankOneProj ψ * rankOneProj ψ) r r =
        (ψ r * star (ψ r)) * (∑ c, star (ψ c) * ψ c) := fun r ↦ by
      simp only [Matrix.mul_apply, rankOneProj, Matrix.of_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ by ring
    simp_rw [hfac, hnorm_sq, mul_one]
    have hcomm : ∑ r : Fin (twoJ + 1), ψ r * star (ψ r) = ∑ r : Fin (twoJ + 1), star (ψ r) * ψ r :=
      Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
    rw [hcomm, hnorm_sq]
  have hint_sq_one : sphereMuIntegral twoJ (fun n ↦ f n ^ 2) = 1 := by
    have htr := hΔ.tracial (rankOneProj ψ) (rankOneProj ψ)
    rw [htr_self] at htr
    have hfn : (fun n ↦ wignerFn Δ (rankOneProj ψ) n * wignerFn Δ (rankOneProj ψ) n) =
        fun n ↦ ((f n ^ 2 : ℝ) : ℂ) := by
      funext n; rw [hW_real n, ← sq, Complex.ofReal_pow]
    have hc_sq : Continuous (fun n ↦ f n ^ 2) := hf_cont.pow 2
    rw [hfn, sphereMuIntegralC_ofReal twoJ _ hc_sq] at htr
    exact Complex.ofReal_eq_one.mp htr
  -- Compactness of `S²` gives `n_max` maximizing `|f n|` and `n_P` maximizing `|f n * f (O n)|`.
  have hS2_compact : IsCompact (Set.univ : Set Sphere2) := by
    have h : IsCompact {v : Vec3 | ‖v‖ = 1} := by
      simpa [Metric.sphere, dist_zero_right] using isCompact_sphere (0 : Vec3) 1
    exact isCompact_iff_isCompact_univ.mp h
  obtain ⟨nMax, _, hnMax⟩ := hS2_compact.exists_isMaxOn ⟨ezS2, Set.mem_univ _⟩
    hf_cont.abs.continuousOn
  let Mf : ℝ := |f nMax|
  have hMf_ge : ∀ n : Sphere2, |f n| ≤ Mf := fun n ↦ hnMax (Set.mem_univ n)
  have hMf_sq_lb : 1 ≤ ((twoJ : ℝ) + 1) * Mf ^ 2 := by
    have hc_sq : Continuous (fun n ↦ f n ^ 2) := hf_cont.pow 2
    have hle := sphereMuIntegral_mono (twoJ := twoJ) hc_sq continuous_const
      (fun n ↦ by rw [← sq_abs (f n)]; exact pow_le_pow_left₀ (abs_nonneg _) (hMf_ge n) 2)
    rw [hint_sq_one, sphereMuIntegral_const] at hle
    exact hle
  have hMf_pos : 0 < Mf := by
    have h1 : 0 < ((twoJ : ℝ) + 1) := by positivity
    have hsq_pos : 0 < Mf ^ 2 := by nlinarith
    have hnn : 0 ≤ Mf := abs_nonneg _
    nlinarith
  have hMf_lb : 1 / Real.sqrt ((twoJ : ℝ) + 1) ≤ Mf := by
    have hpos : 0 < Real.sqrt ((twoJ : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    rw [div_le_iff₀ hpos]
    have hsq : 1 ^ 2 ≤ (Mf * Real.sqrt ((twoJ : ℝ) + 1)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith
    nlinarith [mul_nonneg hMf_pos.le hpos.le]
  -- Step 3: Great-circle Mahler product inequality `M_P ≥ 2^{-4 * twoJ} * M_f²`.
  obtain ⟨nP, _, hnP⟩ := hS2_compact.exists_isMaxOn ⟨ezS2, Set.mem_univ _⟩
    (hf_cont.mul (hf_cont.comp hO_cont)).abs.continuousOn
  let MP : ℝ := |f nP * f (O nP)|
  have hMP_ge : ∀ n : Sphere2, |f n * f (O n)| ≤ MP := fun n ↦ hnP (Set.mem_univ n)
  have hMP_mahler : (2 : ℝ) ^ (-(4 * (twoJ : ℤ))) * Mf ^ 2 ≤ MP := by
    obtain ⟨u, t0, hu_orth, ht0⟩ := exists_greatCircle_connecting nMax (O nMax)
    have hγ_norm : ∀ t : ℝ, ‖Real.cos t • nMax.1 + Real.sin t • u.1‖ = 1 := fun t ↦ by
      have hn1_sq : dot3 nMax.1 nMax.1 = 1 := by
        have := norm_sq_vec3 nMax.1; rw [nMax.2, one_pow] at this; unfold dot3; linarith
      have hu_sq : dot3 u.1 u.1 = 1 := by
        have := norm_sq_vec3 u.1; rw [u.2, one_pow] at this; unfold dot3; linarith
      have hsc := Real.cos_sq_add_sin_sq t
      have hsq : ‖Real.cos t • nMax.1 + Real.sin t • u.1‖ ^ 2 = 1 := by
        rw [norm_sq_vec3]; unfold dot3 at *
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        linear_combination Real.cos t ^ 2 * hn1_sq + Real.sin t ^ 2 * hu_sq +
          2 * Real.cos t * Real.sin t * hu_orth + hsc
      nlinarith [norm_nonneg (Real.cos t • nMax.1 + Real.sin t • u.1)]
    let γ : ℝ → Sphere2 := fun t ↦ ⟨Real.cos t • nMax.1 + Real.sin t • u.1, hγ_norm t⟩
    let q1 : ℝ → ℂ := fun t ↦ (f (γ t) : ℂ)
    let q2 : ℝ → ℂ := fun t ↦ (f (O (γ t)) : ℂ)
    have hq1_trig : IsTrigPoly twoJ q1 := by
      obtain ⟨P1, hdeg1, hP1⟩ := hΔ.poly_deg (rankOneProj ψ)
      have h := isTrigPoly_eval_greatCircle P1 hdeg1 nMax.1 u.1
      convert h using 1; funext t; rw [← hP1 (γ t), hW_real (γ t)]
    have hq2_trig : IsTrigPoly twoJ q2 := by
      obtain ⟨P2, hdeg2, hP2⟩ := hΔ.poly_deg (rankOneProj φ)
      have h := isTrigPoly_eval_greatCircle P2 hdeg2 nMax.1 u.1
      convert h using 1; funext t; rw [← hP2 (γ t), hWφ_eq (γ t)]
    have hmah := lemma_5_1_mahler_product_inequality twoJ q1 q2 hq1_trig hq2_trig
    have hbdd1 : BddAbove (Set.range fun t ↦ ‖q1 t‖) := ⟨Mf, by
      rintro _ ⟨t, rfl⟩; simpa [q1, Complex.norm_real, Real.norm_eq_abs] using hMf_ge (γ t)⟩
    have hbdd2 : BddAbove (Set.range fun t ↦ ‖q2 t‖) := ⟨Mf, by
      rintro _ ⟨t, rfl⟩; simpa [q2, Complex.norm_real, Real.norm_eq_abs] using hMf_ge (O (γ t))⟩
    have hsup1 : Mf ≤ sSup (Set.range fun t ↦ ‖q1 t‖) := by
      have h0 : γ 0 = nMax := by ext i; simp [γ]
      have hval : ‖q1 0‖ = Mf := by simp [q1, h0, Mf, Complex.norm_real, Real.norm_eq_abs]
      rw [← hval]; exact le_csSup hbdd1 ⟨0, rfl⟩
    have hsup2 : Mf ≤ sSup (Set.range fun t ↦ ‖q2 t‖) := by
      have h0 : γ t0 = O nMax := Subtype.ext ht0.symm
      have hval : ‖q2 t0‖ = Mf := by
        simp [q2, h0, hO_inv nMax, Mf, Complex.norm_real, Real.norm_eq_abs]
      rw [← hval]; exact le_csSup hbdd2 ⟨t0, rfl⟩
    have hsup12 : sSup (Set.range fun t ↦ ‖q1 t * q2 t‖) ≤ MP := by
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨t, rfl⟩
      have heq : ‖q1 t * q2 t‖ = |f (γ t) * f (O (γ t))| := by
        simp [q1, q2, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]
      dsimp only; rw [heq]; exact hMP_ge (γ t)
    have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ (-(4 * (twoJ : ℤ))) := by positivity
    calc (2 : ℝ) ^ (-(4 * (twoJ : ℤ))) * Mf ^ 2
        = (2 : ℝ) ^ (-(4 * (twoJ : ℤ))) * Mf * Mf := by ring
      _ ≤ (2 : ℝ) ^ (-(4 * (twoJ : ℤ))) * sSup (Set.range fun t ↦ ‖q1 t‖) *
            sSup (Set.range fun t ↦ ‖q2 t‖) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hsup1 h2pos) hsup2 hMf_pos.le ?_
          exact mul_nonneg h2pos (hMf_pos.le.trans hsup1)
      _ ≤ sSup (Set.range fun t ↦ ‖q1 t * q2 t‖) := hmah
      _ ≤ MP := hsup12
  -- Step 4: Spherical Nikolskii inequality `MP ≤ (2 * twoJ + 1)² * sphereNormIntegral |P|`.
  let P : Sphere2 → ℂ := fun n ↦ wignerFn Δ (rankOneProj ψ) n * wignerFn Δ (rankOneProj φ) n
  have hP_poly : IsSphericalPoly (2 * twoJ) P := by
    have h := isSphericalPoly_mul (hΔ.poly_deg (rankOneProj ψ)) (hΔ.poly_deg (rankOneProj φ))
    rwa [show twoJ + twoJ = 2 * twoJ by omega] at h
  have hnik := lemma_5_2_spherical_nikolskii_inequality (2 * twoJ) P hP_poly nP
  have hP_norm : ∀ n : Sphere2, ‖P n‖ = |f n * f (O n)| := fun n ↦ by
    dsimp [P]; rw [hW_real n, hWφ_eq n, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]
  simp_rw [hP_norm] at hnik
  -- Step 5: `W_+ / W_-` decomposition: `∫ |f(n) f(O n)| dμ = 4 ∫ f_+(n) f_-(O n) dμ ≤ 4 Mf N(ψ)`.
  let fp : Sphere2 → ℝ := fun n ↦ max (f n) 0
  let fm : Sphere2 → ℝ := fun n ↦ max (-f n) 0
  have hfp_cont : Continuous fp := hf_cont.max continuous_const
  have hfm_cont : Continuous fm := hf_cont.neg.max continuous_const
  have halg : ∀ n : Sphere2,
      |f n * f (O n)| - f n * f (O n) = 2 * (fp n * fm (O n) + fm n * fp (O n)) := by
    intro n
    dsimp [fp, fm]
    rcases le_total 0 (f n) with h1 | h1 <;> rcases le_total 0 (f (O n)) with h2 | h2
    · rw [abs_of_nonneg (mul_nonneg h1 h2), max_eq_left h1, max_eq_left h2,
        max_eq_right (by linarith : -f n ≤ 0), max_eq_right (by linarith : -f (O n) ≤ 0)]; ring
    · rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos h1 h2), max_eq_left h1,
        max_eq_right h2, max_eq_right (by linarith : -f n ≤ 0),
        max_eq_left (by linarith : 0 ≤ -f (O n))]; ring
    · rw [abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg h1 h2), max_eq_right h1,
        max_eq_left h2, max_eq_left (by linarith : 0 ≤ -f n),
        max_eq_right (by linarith : -f (O n) ≤ 0)]; ring
    · rw [abs_of_nonneg (mul_nonneg_of_nonpos_of_nonpos h1 h2), max_eq_right h1,
        max_eq_right h2, max_eq_left (by linarith : 0 ≤ -f n),
        max_eq_left (by linarith : 0 ≤ -f (O n))]; ring
  have hsym : sphereMuIntegral twoJ (fun n ↦ fm n * fp (O n)) =
      sphereMuIntegral twoJ (fun n ↦ fp n * fm (O n)) := by
    have hcm : Continuous (fun n ↦ fm n * fp (O n)) := hfm_cont.mul (hfp_cont.comp hO_cont)
    have hinv := sphereMuIntegral_rodriguesS2 twoJ a0 (-Real.pi) hcm
    rw [← hinv]
    congr 1; funext n; change fm (O n) * fp (O (O n)) = fp n * fm (O n); rw [hO_inv n]; ring
  have hl1_eq : sphereMuIntegral twoJ (fun n ↦ |f n * f (O n)|) =
      4 * sphereMuIntegral twoJ (fun n ↦ fp n * fm (O n)) := by
    have hc_prod : Continuous (fun n ↦ f n * f (O n)) := hf_cont.mul (hf_cont.comp hO_cont)
    have hc_abs : Continuous (fun n ↦ |f n * f (O n)|) := hc_prod.abs
    have h1 := sphereMuIntegral_sub (twoJ := twoJ) hc_abs hc_prod
    rw [hint_prod_zero, sub_zero] at h1
    rw [← h1]
    have h2 : (fun n ↦ |f n * f (O n)| - f n * f (O n)) =
        fun n ↦ 2 * (fp n * fm (O n) + fm n * fp (O n)) := funext halg
    have hc1 : Continuous (fun n ↦ fp n * fm (O n)) := hfp_cont.mul (hfm_cont.comp hO_cont)
    have hc2 : Continuous (fun n ↦ fm n * fp (O n)) := hfm_cont.mul (hfp_cont.comp hO_cont)
    rw [h2, sphereMuIntegral_const_mul, sphereMuIntegral_add hc1 hc2, hsym]
    ring
  have hl1_le : sphereMuIntegral twoJ (fun n ↦ |f n * f (O n)|) ≤ 4 * Mf * wignerNegativity Δ ψ := by
    rw [hl1_eq]
    have hle : sphereMuIntegral twoJ (fun n ↦ fp n * fm (O n)) ≤
        sphereMuIntegral twoJ (fun n ↦ Mf * fm (O n)) := by
      refine sphereMuIntegral_mono (hfp_cont.mul (hfm_cont.comp hO_cont))
        (continuous_const.mul (hfm_cont.comp hO_cont)) fun n ↦ ?_
      refine mul_le_mul_of_nonneg_right ?_ (le_max_right _ _)
      dsimp [fp]; exact max_le ((le_abs_self _).trans (hMf_ge n)) hMf_pos.le
    rw [sphereMuIntegral_const_mul, sphereMuIntegral_rodriguesS2 twoJ a0 (-Real.pi) hfm_cont] at hle
    change 4 * sphereMuIntegral twoJ (fun n ↦ fp n * fm (O n)) ≤ 4 * Mf * sphereMuIntegral twoJ fm
    linarith
  -- Combine Steps 2, 3, 4, 5 to get Part 1: `wignerNegativity Δ ψ ≥ negativityLB twoJ`.
  have hpart1 : wignerNegativity Δ ψ ≥ negativityLB twoJ := by
    have hmu_eq : sphereMuIntegral twoJ (fun n ↦ |f n * f (O n)|) =
        ((twoJ : ℝ) + 1) * sphereNormIntegral (fun n ↦ |f n * f (O n)|) := rfl
    have hdeg_pos : (0 : ℝ) < (2 * (twoJ : ℝ) + 1) ^ 2 := by positivity
    have hnik' : MP ≤ (2 * (twoJ : ℝ) + 1) ^ 2 * sphereNormIntegral (fun n ↦ |f n * f (O n)|) := by
      dsimp [MP]; convert hnik using 2; push_cast; ring
    have hchain : ((twoJ : ℝ) + 1) * ((2 : ℝ) ^ (-(4 * (twoJ : ℤ))) * Mf ^ 2) ≤
        (2 * (twoJ : ℝ) + 1) ^ 2 * (4 * Mf * wignerNegativity Δ ψ) := by
      have h1 : ((twoJ : ℝ) + 1) * MP ≤
          (2 * (twoJ : ℝ) + 1) ^ 2 * sphereMuIntegral twoJ (fun n ↦ |f n * f (O n)|) := by
        rw [hmu_eq]
        have := mul_le_mul_of_nonneg_left hnik' (by positivity : (0 : ℝ) ≤ (twoJ : ℝ) + 1)
        linarith
      have h2 : ((twoJ : ℝ) + 1) * ((2 : ℝ) ^ (-(4 * (twoJ : ℤ))) * Mf ^ 2) ≤ ((twoJ : ℝ) + 1) * MP :=
        mul_le_mul_of_nonneg_left hMP_mahler (by positivity)
      have h3 : (2 * (twoJ : ℝ) + 1) ^ 2 * sphereMuIntegral twoJ (fun n ↦ |f n * f (O n)|) ≤
          (2 * (twoJ : ℝ) + 1) ^ 2 * (4 * Mf * wignerNegativity Δ ψ) :=
        mul_le_mul_of_nonneg_left hl1_le hdeg_pos.le
      linarith
    -- Cancel `Mf > 0` and substitute `Mf ≥ 1 / √(twoJ + 1)`.
    have hcancel : ((twoJ : ℝ) + 1) * ((2 : ℝ) ^ (-(4 * (twoJ : ℤ))) * Mf) ≤
        4 * (2 * (twoJ : ℝ) + 1) ^ 2 * wignerNegativity Δ ψ := by
      have : Mf * (((twoJ : ℝ) + 1) * ((2 : ℝ) ^ (-(4 * (twoJ : ℤ))) * Mf)) ≤
          Mf * (4 * (2 * (twoJ : ℝ) + 1) ^ 2 * wignerNegativity Δ ψ) := by linarith
      exact le_of_mul_le_mul_left this hMf_pos
    have hsqrt_pos : 0 < Real.sqrt ((twoJ : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have hsub : Real.sqrt ((twoJ : ℝ) + 1) * (2 : ℝ) ^ (-(4 * (twoJ : ℤ))) ≤
        ((twoJ : ℝ) + 1) * ((2 : ℝ) ^ (-(4 * (twoJ : ℤ))) * Mf) := by
      have h1 : ((twoJ : ℝ) + 1) * (1 / Real.sqrt ((twoJ : ℝ) + 1)) = Real.sqrt ((twoJ : ℝ) + 1) := by
        field_simp [hsqrt_pos.ne']
        exact (Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (twoJ : ℝ) + 1)).symm
      have h2 : ((twoJ : ℝ) + 1) * (2 : ℝ) ^ (-(4 * (twoJ : ℤ))) * (1 / Real.sqrt ((twoJ : ℝ) + 1)) ≤
          ((twoJ : ℝ) + 1) * (2 : ℝ) ^ (-(4 * (twoJ : ℤ))) * Mf :=
        mul_le_mul_of_nonneg_left hMf_lb (by positivity)
      have h3 : ((twoJ : ℝ) + 1) * (2 : ℝ) ^ (-(4 * (twoJ : ℤ))) * (1 / Real.sqrt ((twoJ : ℝ) + 1)) =
          Real.sqrt ((twoJ : ℝ) + 1) * (2 : ℝ) ^ (-(4 * (twoJ : ℤ))) := by
        calc ((twoJ : ℝ) + 1) * (2 : ℝ) ^ (-(4 * (twoJ : ℤ))) * (1 / Real.sqrt ((twoJ : ℝ) + 1))
            = (((twoJ : ℝ) + 1) * (1 / Real.sqrt ((twoJ : ℝ) + 1))) * (2 : ℝ) ^ (-(4 * (twoJ : ℤ))) := by ring
          _ = Real.sqrt ((twoJ : ℝ) + 1) * (2 : ℝ) ^ (-(4 * (twoJ : ℤ))) := by rw [h1]
      linarith
    unfold negativityLB
    rw [ge_iff_le, div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (2 * (twoJ : ℝ) + 1) ^ 2)]
    linarith
  -- Step 6: Part 2 follows from `wignerNegativity Δ ψ ≤ (twoJ + 1) * max (-f n)`.
  refine ⟨hpart1, ?_⟩
  obtain ⟨nMin, _, hnMin⟩ := hS2_compact.exists_isMaxOn ⟨ezS2, Set.mem_univ _⟩
    hfm_cont.continuousOn
  refine ⟨nMin, ?_⟩
  have hneg_le : wignerNegativity Δ ψ ≤ ((twoJ : ℝ) + 1) * fm nMin := by
    have hle := sphereMuIntegral_mono (twoJ := twoJ) hfm_cont continuous_const
      (fun n ↦ hnMin (Set.mem_univ n))
    rw [sphereMuIntegral_const] at hle
    exact hle
  have hfm_pos : 0 < fm nMin := by
    have hlb_pos : 0 < negativityLB twoJ := by unfold negativityLB; positivity
    have : 0 < ((twoJ : ℝ) + 1) * fm nMin := by linarith
    have h1 : (0 : ℝ) < (twoJ : ℝ) + 1 := by positivity
    nlinarith
  have hfm_eq : fm nMin = -f nMin := by
    dsimp [fm] at hfm_pos ⊢
    exact max_eq_left (by by_contra h; push Not at h; rw [max_eq_right h.le] at hfm_pos; linarith)
  rw [hfm_eq] at hneg_le
  have hdiv : negativityLB twoJ / ((twoJ : ℝ) + 1) = pointwiseNegLB twoJ := by
    unfold negativityLB pointwiseNegLB
    have hsq : Real.sqrt ((twoJ : ℝ) + 1) ^ 2 = (twoJ : ℝ) + 1 := Real.sq_sqrt (by positivity)
    have hne1 : Real.sqrt ((twoJ : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hne2 : (2 * (twoJ : ℝ) + 1) ^ 2 ≠ 0 := by positivity
    have hne3 : ((twoJ : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hne1, hne2, hne3]
    rw [hsq]
  rw [ge_iff_le, ← hdiv, div_le_iff₀ (by positivity : (0 : ℝ) < (twoJ : ℝ) + 1)]
  linarith

/-! ### 3. Proof of Corollary 5.3 (Mixed-State Purity Threshold) -/

lemma wignerPureReal_abs_le_sqrt {twoJ : ℕ} {Δ : Sphere2 → SpinOp twoJ}
    (hΔ : IsSphericalSWKernel twoJ Δ) (φ : SpinHilbert twoJ) (hφ : ‖φ‖ = 1) (n : Sphere2) :
    |wignerPureReal Δ φ n| ≤ Real.sqrt ((twoJ : ℝ) + 1) := by
  have hhs : ∑ r : Fin (twoJ + 1), ∑ c : Fin (twoJ + 1), ‖Δ n r c‖ ^ 2 = (twoJ : ℝ) + 1 := by
    have htr := hΔ.sq_trace n
    have htr_re := congr_arg Complex.re htr
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re] at htr_re
    rw [← htr_re]
    unfold Matrix.trace Matrix.diag; rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hcr : Δ n c r = star (Δ n r c) := by
      have := congr_fun (congr_fun (hΔ.hermitian n) c) r
      simpa [Matrix.conjTranspose_apply] using this.symm
    rw [hcr, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hnorm_φ : ∑ c : Fin (twoJ + 1), ‖φ c‖ ^ 2 = 1 := by
    have hsq : ‖φ‖ ^ 2 = 1 := by rw [hφ, one_pow]
    rwa [EuclideanSpace.norm_sq_eq] at hsq
  have hsq_le : ‖expectVal (Δ n) φ‖ ^ 2 ≤ (twoJ : ℝ) + 1 := by
    have h1 : ‖expectVal (Δ n) φ‖ ≤ ∑ r : Fin (twoJ + 1), ‖φ r‖ * ‖∑ c, Δ n r c * φ c‖ := by
      unfold expectVal
      calc ‖∑ r, ∑ c, star (φ r) * Δ n r c * φ c‖
          ≤ ∑ r, ‖∑ c, star (φ r) * Δ n r c * φ c‖ := norm_sum_le _ _
        _ = ∑ r, ‖φ r‖ * ‖∑ c, Δ n r c * φ c‖ := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            have hfac : ∑ c, star (φ r) * Δ n r c * φ c = star (φ r) * ∑ c, Δ n r c * φ c := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ by ring
            rw [hfac, norm_mul, norm_star]
    have hcs1 : (∑ r : Fin (twoJ + 1), ‖φ r‖ * ‖∑ c, Δ n r c * φ c‖) ^ 2 ≤
        (∑ r : Fin (twoJ + 1), ‖φ r‖ ^ 2) * (∑ r : Fin (twoJ + 1), ‖∑ c, Δ n r c * φ c‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    have hcs2 : ∀ r : Fin (twoJ + 1), ‖∑ c, Δ n r c * φ c‖ ^ 2 ≤
        (∑ c : Fin (twoJ + 1), ‖Δ n r c‖ ^ 2) * (∑ c : Fin (twoJ + 1), ‖φ c‖ ^ 2) := fun r ↦ by
      have htri : ‖∑ c, Δ n r c * φ c‖ ≤ ∑ c, ‖Δ n r c‖ * ‖φ c‖ := by
        calc ‖∑ c, Δ n r c * φ c‖ ≤ ∑ c, ‖Δ n r c * φ c‖ := norm_sum_le _ _
          _ = ∑ c, ‖Δ n r c‖ * ‖φ c‖ := by simp_rw [norm_mul]
      calc ‖∑ c, Δ n r c * φ c‖ ^ 2
          ≤ (∑ c, ‖Δ n r c‖ * ‖φ c‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
        _ ≤ (∑ c, ‖Δ n r c‖ ^ 2) * (∑ c, ‖φ c‖ ^ 2) := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    have hrow : ∑ r : Fin (twoJ + 1), ‖∑ c, Δ n r c * φ c‖ ^ 2 ≤ (twoJ : ℝ) + 1 := by
      calc ∑ r, ‖∑ c, Δ n r c * φ c‖ ^ 2
          ≤ ∑ r, (∑ c, ‖Δ n r c‖ ^ 2) * (∑ c, ‖φ c‖ ^ 2) := Finset.sum_le_sum fun r _ ↦ hcs2 r
        _ = ∑ r, ∑ c, ‖Δ n r c‖ ^ 2 := by simp_rw [hnorm_φ, mul_one]
        _ = (twoJ : ℝ) + 1 := hhs
    rw [hnorm_φ, one_mul] at hcs1
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (hcs1.trans hrow)
  have hre_le : |wignerPureReal Δ φ n| ≤ ‖expectVal (Δ n) φ‖ := Complex.abs_re_le_norm _
  have hsq2 : |wignerPureReal Δ φ n| ^ 2 ≤ Real.sqrt ((twoJ : ℝ) + 1) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    exact (pow_le_pow_left₀ (abs_nonneg _) hre_le 2).trans hsq_le
  nlinarith [abs_nonneg (wignerPureReal Δ φ n), Real.sqrt_nonneg ((twoJ : ℝ) + 1)]

/-- **Corollary 5.3 (Mixed-State Purity Threshold)** (Section 5.2, Eq. 5.7, p. 17). -/
theorem corollary_5_3_mixed_state_purity_threshold
    (twoJ : ℕ) (htwoJ : 0 < twoJ)
    (Δ : Sphere2 → SpinOp twoJ) (hΔ : IsSphericalSWKernel twoJ Δ)
    (ρ : SpinOp twoJ) (hρ : IsDensityOp ρ) :
    ((∃ ψ : SpinHilbert twoJ, ‖ψ‖ = 1 ∧ (expectVal ρ ψ).re > 1 - epsJ twoJ) →
      ∃ n : Sphere2, wignerMixedReal Δ ρ n < 0) ∧
    (((ρ * ρ).trace).re > 1 - 2 * epsJ twoJ * (1 - epsJ twoJ) →
      ∃ n : Sphere2, wignerMixedReal Δ ρ n < 0) := by
  have hherm : ρ.IsHermitian := hρ.1.isHermitian
  let b := hherm.eigenvectorBasis
  let ev : Fin (twoJ + 1) → ℝ := hherm.eigenvalues
  have hev_nonneg : ∀ k, 0 ≤ ev k := fun k ↦ hρ.1.eigenvalues_nonneg k
  have hb_norm : ∀ k, ‖b k‖ = 1 := fun k ↦ b.orthonormal.1 k
  -- Spectral expansion of `ρ`: `ρ = ∑ k, (ev k : ℂ) • rankOneProj (b k)`.
  have hρ_spec : ρ = ∑ k : Fin (twoJ + 1), (ev k : ℂ) • rankOneProj (b k) := by
    have hU := hherm.spectral_theorem
    -- Verify entrywise using `b.repr` / `eigenvectorUnitary`.
    ext r c
    have hmul : (ρ *ᵥ (dickeBasis twoJ c).ofLp) r =
        ((∑ k : Fin (twoJ + 1), (ev k : ℂ) • rankOneProj (b k)) *ᵥ (dickeBasis twoJ c).ofLp) r := by
      have hdecomp : dickeBasis twoJ c = ∑ k : Fin (twoJ + 1), (inner ℂ (b k) (dickeBasis twoJ c)) • b k :=
        (b.sum_repr' (dickeBasis twoJ c)).symm
      have hlin : ρ *ᵥ (dickeBasis twoJ c).ofLp =
          ∑ k : Fin (twoJ + 1), (inner ℂ (b k) (dickeBasis twoJ c)) • (ρ *ᵥ (b k).ofLp) := by
        conv_lhs => rw [hdecomp]
        simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Matrix.mulVec_sum, Matrix.mulVec_smul]
      rw [hlin]
      have heig : ∀ k : Fin (twoJ + 1), ρ *ᵥ (b k).ofLp = (ev k : ℂ) • (b k).ofLp := fun k ↦ by
        simpa [b, ev] using hherm.mulVec_eigenvectorBasis k
      simp_rw [heig]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, rankOneProj, Matrix.of_apply,
        Finset.sum_mul]
      conv_rhs => rw [Finset.sum_comm]
      have hbc : ∀ k : Fin (twoJ + 1), inner ℂ (b k) (dickeBasis twoJ c) = star (b k c) := fun k ↦ by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        rw [Finset.sum_eq_single c]
        · simp [dickeBasis, Pi.star_apply]
        · intro i _ hi; simp [dickeBasis, hi, hi.symm]
        · intro h; exact absurd (Finset.mem_univ c) h
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hbc k]
      rw [Finset.sum_eq_single c]
      · simp [dickeBasis]; ring
      · intro i _ hi; simp [dickeBasis, hi, hi.symm]
      · intro h; exact absurd (Finset.mem_univ c) h
    have hlhs : (ρ *ᵥ (dickeBasis twoJ c).ofLp) r = ρ r c := by
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single c]
      · simp [dickeBasis]
      · intro i _ hi; simp [dickeBasis, hi, hi.symm]
      · intro h; exact absurd (Finset.mem_univ c) h
    have hrhs : ((∑ k : Fin (twoJ + 1), (ev k : ℂ) • rankOneProj (b k)) *ᵥ (dickeBasis twoJ c).ofLp) r =
        (∑ k : Fin (twoJ + 1), (ev k : ℂ) • rankOneProj (b k)) r c := by
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single c]
      · simp [dickeBasis]
      · intro i _ hi; simp [dickeBasis, hi, hi.symm]
      · intro h; exact absurd (Finset.mem_univ c) h
    rw [← hlhs, ← hrhs]; exact hmul
  have hsum_ev : ∑ k : Fin (twoJ + 1), ev k = 1 := by
    have htr := hρ.2
    rw [hρ_spec, Matrix.trace_sum] at htr
    have hterm : ∀ k : Fin (twoJ + 1), ((ev k : ℂ) • rankOneProj (b k)).trace = (ev k : ℂ) := fun k ↦ by
      rw [Matrix.trace_smul, smul_eq_mul]
      have htr1 : (rankOneProj (b k)).trace = 1 := by
        unfold Matrix.trace Matrix.diag
        have hsq : ‖b k‖ ^ 2 = 1 := by rw [hb_norm k, one_pow]
        rw [EuclideanSpace.norm_sq_eq] at hsq
        have hre : (∑ r : Fin (twoJ + 1), rankOneProj (b k) r r) =
            ((∑ r : Fin (twoJ + 1), ‖b k r‖ ^ 2 : ℝ) : ℂ) := by
          push_cast; refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp only [rankOneProj, Matrix.of_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
        rw [hre, hsq, Complex.ofReal_one]
      rw [htr1, mul_one]
    simp_rw [hterm] at htr
    have hre := congr_arg Complex.re htr
    simpa [Complex.re_sum] using hre
  -- Express `wignerMixedReal Δ ρ n = ∑ k, ev k * wignerPureReal Δ (b k) n`.
  have hwig_spec : ∀ n : Sphere2,
      wignerMixedReal Δ ρ n = ∑ k : Fin (twoJ + 1), ev k * wignerPureReal Δ (b k) n := fun n ↦ by
    unfold wignerMixedReal wignerFn
    rw [hρ_spec, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    have h1 : (rankOneProj (b k) * Δ n).trace = wignerFn Δ (rankOneProj (b k)) n := rfl
    rw [h1, wignerFn_rankOneProj_eq_expectVal, expectVal_hermitian_eq_re (hΔ.hermitian n) (b k),
      ← Complex.ofReal_mul, Complex.ofReal_re]
    rfl
  -- Pick `k0` achieving `λ_max = max_k ev k`.
  obtain ⟨k0, _, hk0⟩ := Finset.exists_max_image Finset.univ ev Finset.univ_nonempty
  -- Helper: if `ev k0 > 1 - epsJ twoJ`, then `∃ n, wignerMixedReal Δ ρ n < 0`.
  have hfrom_lmax : ev k0 > 1 - epsJ twoJ → ∃ n : Sphere2, wignerMixedReal Δ ρ n < 0 := by
    intro hlmax
    obtain ⟨_, n0, hn0⟩ := theorem_1_2_quantitative_wigner_negativity twoJ htwoJ Δ hΔ (b k0) (hb_norm k0)
    refine ⟨n0, ?_⟩
    rw [hwig_spec n0, ← Finset.add_sum_erase _ _ (Finset.mem_univ k0)]
    have hrest : ∑ k ∈ Finset.univ.erase k0, ev k * wignerPureReal Δ (b k) n0 ≤
        (1 - ev k0) * Real.sqrt ((twoJ : ℝ) + 1) := by
      have hsum_rest : ∑ k ∈ Finset.univ.erase k0, ev k = 1 - ev k0 := by
        have := Finset.add_sum_erase Finset.univ ev (Finset.mem_univ k0)
        linarith
      calc ∑ k ∈ Finset.univ.erase k0, ev k * wignerPureReal Δ (b k) n0
          ≤ ∑ k ∈ Finset.univ.erase k0, ev k * Real.sqrt ((twoJ : ℝ) + 1) := by
            refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
              ((le_abs_self _).trans (wignerPureReal_abs_le_sqrt hΔ (b k) (hb_norm k) n0))
              (hev_nonneg k)
        _ = (∑ k ∈ Finset.univ.erase k0, ev k) * Real.sqrt ((twoJ : ℝ) + 1) := by rw [← Finset.sum_mul]
        _ = (1 - ev k0) * Real.sqrt ((twoJ : ℝ) + 1) := by rw [hsum_rest]
    have hfirst : ev k0 * wignerPureReal Δ (b k0) n0 ≤ ev k0 * (-pointwiseNegLB twoJ) :=
      mul_le_mul_of_nonneg_left (by linarith) (hev_nonneg k0)
    -- Show `(1 - epsJ twoJ) * (-pointwiseNegLB twoJ) + epsJ twoJ * √(twoJ + 1) = 0`.
    have hbal : (1 - epsJ twoJ) * (-pointwiseNegLB twoJ) + epsJ twoJ * Real.sqrt ((twoJ : ℝ) + 1) = 0 := by
      set R : ℝ := 4 * ((twoJ : ℝ) + 1) * (2 * (twoJ : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (4 * twoJ)
      have hR_pos : 0 < R := by dsimp [R]; positivity
      have heps_eq : epsJ twoJ = 1 / (1 + R) := rfl
      have hpt_eq : pointwiseNegLB twoJ = Real.sqrt ((twoJ : ℝ) + 1) / R := by
        unfold pointwiseNegLB; dsimp [R]
        have hsq : Real.sqrt ((twoJ : ℝ) + 1) ^ 2 = (twoJ : ℝ) + 1 := Real.sq_sqrt (by positivity)
        have hpow : (2 : ℝ) ^ (-(4 * (twoJ : ℤ))) = ((2 : ℝ) ^ (4 * twoJ))⁻¹ := by
          rw [show (4 * (twoJ : ℤ)) = ((4 * twoJ : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
        rw [hpow]
        have hne1 : Real.sqrt ((twoJ : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        have hne2 : (2 * (twoJ : ℝ) + 1) ^ 2 ≠ 0 := by positivity
        have hne3 : (2 : ℝ) ^ (4 * twoJ) ≠ 0 := by positivity
        have hne4 : ((twoJ : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hne1, hne2, hne3, hne4]
        rw [hsq]
      rw [heps_eq, hpt_eq]
      have h1R : 1 + R ≠ 0 := by linarith
      field_simp [hR_pos.ne', h1R]; ring
    have hpos_sum : 0 < pointwiseNegLB twoJ + Real.sqrt ((twoJ : ℝ) + 1) := by
      have : 0 < pointwiseNegLB twoJ := by unfold pointwiseNegLB; positivity
      have : 0 < Real.sqrt ((twoJ : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
      linarith
    have hstrict : ev k0 * (-pointwiseNegLB twoJ) + (1 - ev k0) * Real.sqrt ((twoJ : ℝ) + 1) < 0 := by
      nlinarith
    linarith
  constructor
  · -- Part (a): `∃ ψ, ‖ψ‖ = 1 ∧ (expectVal ρ ψ).re > 1 - epsJ twoJ`.
    rintro ⟨ψ, hψ, hgt⟩
    apply hfrom_lmax
    have hexp_le : (expectVal ρ ψ).re ≤ ev k0 := by
      have hdecomp : expectVal ρ ψ = ∑ k : Fin (twoJ + 1), (ev k : ℂ) * ((‖inner ℂ (b k) ψ‖ ^ 2 : ℝ) : ℂ) := by
        rw [hρ_spec]
        unfold expectVal
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
        trans ∑ r : Fin (twoJ + 1), ∑ k : Fin (twoJ + 1), ∑ c : Fin (twoJ + 1),
            star (ψ r) * ((ev k : ℂ) * rankOneProj (b k) r c) * ψ c
        · refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hinner : inner ℂ (b k) ψ = ∑ r : Fin (twoJ + 1), star (b k r) * ψ r := by
            rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
            exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
          have hsq : ((‖inner ℂ (b k) ψ‖ ^ 2 : ℝ) : ℂ) = star (inner ℂ (b k) ψ) * inner ℂ (b k) ψ := by
            rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
          rw [hsq, hinner, star_sum, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          simp only [rankOneProj, Matrix.of_apply, star_mul', star_star]; ring
      have hre : (expectVal ρ ψ).re = ∑ k : Fin (twoJ + 1), ev k * ‖inner ℂ (b k) ψ‖ ^ 2 := by
        rw [hdecomp, Complex.re_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by
          rw [← Complex.ofReal_mul, Complex.ofReal_re]
      have hparseval : ∑ k : Fin (twoJ + 1), ‖inner ℂ (b k) ψ‖ ^ 2 = 1 := by
        have h := b.sum_sq_norm_inner_right ψ
        rw [hψ, one_pow] at h
        exact h
      rw [hre]
      calc ∑ k, ev k * ‖inner ℂ (b k) ψ‖ ^ 2
          ≤ ∑ k, ev k0 * ‖inner ℂ (b k) ψ‖ ^ 2 :=
            Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hk0 k (Finset.mem_univ k)) (sq_nonneg _)
        _ = ev k0 * ∑ k, ‖inner ℂ (b k) ψ‖ ^ 2 := by rw [← Finset.mul_sum]
        _ = ev k0 := by rw [hparseval, mul_one]
    linarith
  · -- Part (b): `Tr(ρ²).re > 1 - 2 ε_j (1 - ε_j)`.
    intro hpur
    apply hfrom_lmax
    have htr2 : ((ρ * ρ).trace).re = ∑ k : Fin (twoJ + 1), ev k ^ 2 := by
      have hρ2 : ρ * ρ = ∑ k : Fin (twoJ + 1), ((ev k ^ 2 : ℝ) : ℂ) • rankOneProj (b k) := by
        rw [hρ_spec, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_eq_single k]
        · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
          have hP2 : rankOneProj (b k) * rankOneProj (b k) = rankOneProj (b k) := by
            ext r c
            simp only [Matrix.mul_apply, rankOneProj, Matrix.of_apply]
            have hfac : ∀ l, b k r * star (b k l) * (b k l * star (b k c)) =
                (b k r * star (b k c)) * (star (b k l) * b k l) := fun l ↦ by ring
            simp_rw [hfac, ← Finset.mul_sum]
            have hnorm_sq : ∑ l : Fin (twoJ + 1), star (b k l) * b k l = 1 := by
              have hsq : ‖b k‖ ^ 2 = 1 := by rw [hb_norm k, one_pow]
              rw [EuclideanSpace.norm_sq_eq] at hsq
              have hre : (∑ l, star (b k l) * b k l) = ((∑ l, ‖b k l‖ ^ 2 : ℝ) : ℂ) := by
                push_cast; refine Finset.sum_congr rfl fun l _ ↦ ?_
                rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
              rw [hre, hsq, Complex.ofReal_one]
            rw [hnorm_sq, mul_one]
          rw [hP2]; push_cast; ring_nf
        · intro l _ hlk
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
          have horth : rankOneProj (b k) * rankOneProj (b l) = 0 := by
            ext r c
            simp only [Matrix.mul_apply, rankOneProj, Matrix.of_apply, Matrix.zero_apply]
            have hfac : ∀ m, b k r * star (b k m) * (b l m * star (b l c)) =
                (b k r * star (b l c)) * (star (b k m) * b l m) := fun m ↦ by ring
            simp_rw [hfac, ← Finset.mul_sum]
            have hin : ∑ m : Fin (twoJ + 1), star (b k m) * b l m = 0 := by
              have h0 : inner ℂ (b k) (b l) = 0 := b.orthonormal.2 (Ne.symm hlk)
              rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at h0
              simpa [mul_comm] using h0
            rw [hin, mul_zero]
          rw [horth, smul_zero]
        · intro h; exact absurd (Finset.mem_univ k) h
      rw [hρ2, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.trace_smul, smul_eq_mul]
      have htr1 : (rankOneProj (b k)).trace = 1 := by
        unfold Matrix.trace Matrix.diag
        have hsq : ‖b k‖ ^ 2 = 1 := by rw [hb_norm k, one_pow]
        rw [EuclideanSpace.norm_sq_eq] at hsq
        have hre : (∑ r, rankOneProj (b k) r r) = ((∑ r, ‖b k r‖ ^ 2 : ℝ) : ℂ) := by
          push_cast; refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp only [rankOneProj, Matrix.of_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
        rw [hre, hsq, Complex.ofReal_one]
      rw [htr1, mul_one, Complex.ofReal_re]
    -- Contrapositive: if `ev k0 ≤ 1 - epsJ twoJ`, then `∑ ev k ^ 2 ≤ 1 - 2 ε (1 - ε)`.
    by_contra hle
    push Not at hle
    have hε_pos : 0 < epsJ twoJ := by unfold epsJ; positivity
    have hε_lt : epsJ twoJ < 1 / 4 := by
      unfold epsJ
      have h1 : (1 : ℝ) ≤ (twoJ : ℝ) := by exact_mod_cast htwoJ
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (4 * twoJ) := one_le_pow₀ (by norm_num)
      have h3 : (2 : ℝ) ≤ (twoJ : ℝ) + 1 := by linarith
      have h4 : (9 : ℝ) ≤ (2 * (twoJ : ℝ) + 1) ^ 2 := by nlinarith
      have h5 : (18 : ℝ) ≤ ((twoJ : ℝ) + 1) * (2 * (twoJ : ℝ) + 1) ^ 2 := by nlinarith
      have h6 : (18 : ℝ) ≤ ((twoJ : ℝ) + 1) * (2 * (twoJ : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (4 * twoJ) := by nlinarith
      rw [div_lt_iff₀ (by positivity)]
      linarith
    have hbound : ∑ k : Fin (twoJ + 1), ev k ^ 2 ≤ 1 - 2 * epsJ twoJ * (1 - epsJ twoJ) := by
      by_cases hsmall : ev k0 ≤ epsJ twoJ
      · have h1 : ∑ k, ev k ^ 2 ≤ ev k0 * ∑ k, ev k := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun k _ ↦ by
            rw [sq]; exact mul_le_mul_of_nonneg_right (hk0 k (Finset.mem_univ k)) (hev_nonneg k)
        rw [hsum_ev, mul_one] at h1
        nlinarith
      · push Not at hsmall
        have hsum_rest : ∑ k ∈ Finset.univ.erase k0, ev k = 1 - ev k0 := by
          have := Finset.add_sum_erase Finset.univ ev (Finset.mem_univ k0); linarith
        have hsq_rest : ∑ k ∈ Finset.univ.erase k0, ev k ^ 2 ≤ (1 - ev k0) ^ 2 := by
          rw [← hsum_rest]
          have hgen : ∀ (s : Finset (Fin (twoJ + 1))),
              ∑ k ∈ s, ev k ^ 2 ≤ (∑ k ∈ s, ev k) ^ 2 := by
            intro s; classical
            induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ih =>
              rw [Finset.sum_insert ha, Finset.sum_insert ha]
              have hs_nn : 0 ≤ ∑ k ∈ s, ev k := Finset.sum_nonneg fun k _ ↦ hev_nonneg k
              nlinarith [hev_nonneg a]
          exact hgen (Finset.univ.erase k0)
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0)]
        nlinarith
    linarith

end Hudson
