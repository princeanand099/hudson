/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import ChallengeDefs
import Hudson

/-!
# Comparator Solution for *Hudson's Theorem on Compact Phase Spaces*

Proves all 18 locked declarations in `comparator/Challenge.lean` directly from the
`Hudson` library with complete proofs and standard Lean foundations
`[propext, Quot.sound, Classical.choice]`.
-/

open scoped Matrix BigOperators ComplexOrder
open Hudson

namespace HudsonChallenge

theorem proposition_2_2_sw_kernel_exists :
    (∀ (twoJ : ℕ), 0 < twoJ →
      ∃ Δ : SignVector twoJ → Sphere2 → SpinOp twoJ,
        Function.Injective Δ ∧
        (∀ ε, IsSphericalSWKernel twoJ (Δ ε)) ∧
        (∀ Δ' : Sphere2 → SpinOp twoJ,
          Continuous Δ' →
          (∀ n, (Δ' n).IsHermitian) →
          (∀ n, (Δ' n).trace = 1) →
          (∀ a θ n, spinRot twoJ a.1 θ * Δ' n * (spinRot twoJ a.1 θ)ᴴ = Δ' (rodriguesS2 a θ n)) →
          (∀ A B, sphereMuIntegralC twoJ (fun n => wignerFn Δ' A n * wignerFn Δ' B n) = (A * B).trace) →
          ∃! ε, Δ' = Δ ε)) ∧
    IsSphericalSWKernel 1 (spinHalfKernel 1) ∧
    IsSphericalSWKernel 1 (spinHalfKernel (-1)) ∧
    IsSphericalSWKernel 2 canonicalSpin1Kernel :=
  ⟨fun twoJ _ =>
      ⟨Hudson.generalSWKernel twoJ,
        Hudson.generalSWKernel_injective twoJ,
        Hudson.isSphericalSWKernel_general twoJ,
        fun Δ' hcont hherm htrace hcov htracial =>
          Hudson.spherical_sw_kernel_exhaustive_of_minimal twoJ Δ' hcont hherm htrace hcov htracial⟩,
    Hudson.proposition_2_2_sw_kernel_exists.2.1,
    Hudson.proposition_2_2_sw_kernel_exists.2.2.1,
    Hudson.proposition_2_2_sw_kernel_exists.2.2.2⟩

theorem lemma_3_1_zero_locus_riemannian
    {M : Type*} [TopologicalSpace M] [MeasurableSpace M]
    (L : ClosedRiemannianLaplacian M)
    (f : M → ℂ) (lam : ℝ)
    (hf_smooth : L.isSmoothC f)
    (hf_nz : ∃ p, f p ≠ 0)
    (hlam : 0 < lam)
    (heig : ∀ p, L.laplacian f p + (lam : ℂ) * f p = 0) :
    ∃ p0 : M, f p0 = 0 :=
  Hudson.lemma_3_1_zero_locus_riemannian L f lam hf_smooth hf_nz hlam heig

theorem lemma_3_1_zero_locus_sphere
    (j : ℕ) (hj : 1 ≤ j) (P : MvPolynomial (Fin 3) ℂ)
    (hhom : P.IsHomogeneous j)
    (hharm : mvLaplacian3 P = 0)
    (hnz : P ≠ 0) :
    ∃ n0 : Sphere2, MvPolynomial.eval (fun i => (n0.1 i : ℂ)) P = 0 :=
  Hudson.lemma_3_1_zero_locus_sphere j hj P hhom hharm hnz

theorem lemma_3_2_equatorial_pi_rotation_average
    (j : ℕ) (hj : 1 ≤ j) (e1 e2 : Vec3) (n0 : Sphere2)
    (honb : IsRightHandedONB e1 e2 n0.1)
    (P : SpinOp (2 * j)) (hP : IsDickeZeroProj j n0 P) :
    ∀ r c : Fin (2 * j + 1),
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          spinRot (2 * j) (Real.cos φ • e1 + Real.sin φ • e2) Real.pi r c =
      ((-1 : ℂ) ^ j) * P r c :=
  Hudson.lemma_3_2_equatorial_pi_rotation_average j hj e1 e2 n0 honb P hP

theorem proposition_3_3_universal_pi_rotation_orthogonality
    (twoJ : ℕ) (htwoJ : 0 < twoJ)
    (ψ : SpinHilbert twoJ) (hψ : ‖ψ‖ = 1) :
    ∃ a0 : Sphere2, expectVal (spinPiRot twoJ a0) ψ = 0 :=
  Hudson.proposition_3_3_universal_pi_rotation_orthogonality twoJ htwoJ ψ hψ

theorem theorem_1_1_spherical_hudson
    (twoJ : ℕ) (htwoJ : 0 < twoJ)
    (Δ : Sphere2 → SpinOp twoJ) (hΔ : IsSphericalSWKernel twoJ Δ)
    (ψ : SpinHilbert twoJ) (hψ : ‖ψ‖ = 1) :
    sInf (Set.range (wignerPureReal Δ ψ)) < 0 := by
  obtain ⟨n, hn⟩ := Hudson.theorem_1_1_spherical_hudson twoJ htwoJ Δ hΔ ψ hψ
  have hbdd : BddBelow (Set.range (wignerPureReal Δ ψ)) :=
    (isCompact_range (Hudson.wignerFn_rankOneProj_continuous hΔ ψ)).bddBelow
  exact lt_of_le_of_lt (csInf_le hbdd ⟨n, rfl⟩) hn

theorem example_4_1_qubit_wigner_negativity
    (s : ℝ) (hs : s = 1 ∨ s = -1)
    (ψ : SpinHilbert 1) (hψ : ‖ψ‖ = 1) :
    (∃ r : Sphere2,
      r.1 = mkVec3 (2 * (expectVal (spinJx 1) ψ).re)
                   (2 * (expectVal (spinJy 1) ψ).re)
                   (2 * (expectVal (spinJz 1) ψ).re) ∧
      (∀ n : Sphere2, wignerPureReal (spinHalfKernel s) ψ n =
        (1 + s * Real.sqrt 3 * dot3 n.1 r.1) / 2) ∧
      (∀ n : Sphere2, wignerPureReal (spinHalfKernel s) ψ n < 0 ↔
        s * dot3 n.1 r.1 < -(1 / Real.sqrt 3)) ∧
      (∃ nMin : Sphere2, nMin.1 = (-s) • r.1 ∧
        wignerPureReal (spinHalfKernel s) ψ nMin = (1 - Real.sqrt 3) / 2)) ∧
    sInf (Set.range (wignerPureReal (spinHalfKernel s) ψ)) = (1 - Real.sqrt 3) / 2 ∧
    wignerNegativity (spinHalfKernel s) ψ = (2 - Real.sqrt 3) / (2 * Real.sqrt 3) := by
  let r : Sphere2 := ⟨Hudson.qubitBloch ψ, by
    have hsq := Hudson.qubitBloch_norm_sq hψ
    nlinarith [norm_nonneg (Hudson.qubitBloch ψ)]⟩
  have hr_eq : r.1 = mkVec3 (2 * (expectVal (spinJx 1) ψ).re)
                            (2 * (expectVal (spinJy 1) ψ).re)
                            (2 * (expectVal (spinJz 1) ψ).re) := rfl
  have hform : ∀ n : Sphere2, wignerPureReal (spinHalfKernel s) ψ n =
      (1 + s * Real.sqrt 3 * dot3 n.1 r.1) / 2 :=
    fun n => Hudson.wignerPureReal_spinHalfKernel s hψ n
  have hneg_cap : ∀ n : Sphere2,
      wignerPureReal (spinHalfKernel s) ψ n < 0 ↔ s * dot3 n.1 r.1 < -(1 / Real.sqrt 3) := by
    intro n
    rw [hform n]
    have hrt : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hmul : Real.sqrt 3 * (1 / Real.sqrt 3) = 1 := mul_one_div_cancel hrt.ne'
    constructor
    · intro h
      have h1 : Real.sqrt 3 * (s * dot3 n.1 r.1 + 1 / Real.sqrt 3) < 0 := by nlinarith
      have h2 : s * dot3 n.1 r.1 + 1 / Real.sqrt 3 < 0 := by nlinarith
      linarith
    · intro h
      have h1 : s * dot3 n.1 r.1 + 1 / Real.sqrt 3 < 0 := by linarith
      have h2 : Real.sqrt 3 * (s * dot3 n.1 r.1 + 1 / Real.sqrt 3) < 0 :=
        mul_neg_of_pos_of_neg hrt h1
      nlinarith
  let nMin : Sphere2 := ⟨(-s) • r.1, by
    rw [norm_smul, Real.norm_eq_abs, r.2, mul_one]
    rcases hs with rfl | rfl <;> norm_num⟩
  have hr_sq : dot3 r.1 r.1 = 1 := by
    unfold dot3
    have := norm_sq_vec3 r.1
    rw [r.2] at this
    nlinarith
  have hnMin_val : wignerPureReal (spinHalfKernel s) ψ nMin = (1 - Real.sqrt 3) / 2 := by
    rw [hform nMin]
    have hdot : dot3 nMin.1 r.1 = -s := by
      unfold dot3
      simp only [nMin, PiLp.smul_apply, smul_eq_mul]
      unfold dot3 at hr_sq
      linear_combination (-s) * hr_sq
    rw [hdot]
    rcases hs with rfl | rfl <;> ring
  have hlb : ∀ n : Sphere2, (1 - Real.sqrt 3) / 2 ≤ wignerPureReal (spinHalfKernel s) ψ n := by
    intro n
    rw [hform n]
    have hn : n.1 0 ^ 2 + n.1 1 ^ 2 + n.1 2 ^ 2 = 1 := by
      have := norm_sq_vec3 n.1; rw [n.2] at this; linarith
    have hr : r.1 0 ^ 2 + r.1 1 ^ 2 + r.1 2 ^ 2 = 1 := by
      have := norm_sq_vec3 r.1; rw [r.2] at this; linarith
    have hsq : dot3 n.1 r.1 ^ 2 ≤ 1 := by
      unfold dot3
      nlinarith [sq_nonneg (n.1 0 * r.1 1 - n.1 1 * r.1 0),
        sq_nonneg (n.1 0 * r.1 2 - n.1 2 * r.1 0),
        sq_nonneg (n.1 1 * r.1 2 - n.1 2 * r.1 1)]
    have habs1 : -1 ≤ dot3 n.1 r.1 := by nlinarith
    have habs2 : dot3 n.1 r.1 ≤ 1 := by nlinarith
    have hrt : (0 : ℝ) ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    rcases hs with rfl | rfl <;> nlinarith
  have hsInf : sInf (Set.range (wignerPureReal (spinHalfKernel s) ψ)) = (1 - Real.sqrt 3) / 2 := by
    apply le_antisymm
    · have hbdd : BddBelow (Set.range (wignerPureReal (spinHalfKernel s) ψ)) :=
        ⟨(1 - Real.sqrt 3) / 2, by rintro _ ⟨n, rfl⟩; exact hlb n⟩
      exact (csInf_le hbdd ⟨nMin, rfl⟩).trans_eq hnMin_val
    · refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨n, rfl⟩
      exact hlb n
  exact ⟨⟨r, hr_eq, hform, hneg_cap, ⟨nMin, rfl, hnMin_val⟩⟩, hsInf,
    Hudson.example_4_1_qubit_wigner_negativity s hs ψ hψ⟩

theorem example_4_1_spin1_coherent_minimum :
    (∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ φ : ℝ,
      wignerPureReal canonicalSpin1Kernel (dickeBasis 2 2) (spherePtS2 u φ) =
        1 / 3 + u / Real.sqrt 2 + (Real.sqrt 10 / 12) * (3 * u ^ 2 - 1)) ∧
    (∀ n : Sphere2,
      (10 - 4 * Real.sqrt 10) / 30 ≤ wignerPureReal canonicalSpin1Kernel (dickeBasis 2 2) n) ∧
    (wignerPureReal canonicalSpin1Kernel (dickeBasis 2 2) (spherePtS2 (-1 / Real.sqrt 5) 0) =
      (10 - 4 * Real.sqrt 10) / 30) ∧
    (10 - 4 * Real.sqrt 10) / 30 < 0 :=
  Hudson.example_4_1_spin1_coherent_minimum

theorem lemma_5_1_mahler_product_inequality
    (N : ℕ) (q1 q2 : ℝ → ℂ)
    (hq1 : IsTrigPoly N q1) (hq2 : IsTrigPoly N q2) :
    sSup (Set.range fun t => ‖q1 t * q2 t‖) ≥
      (2 : ℝ) ^ (-(4 * (N : ℤ))) *
        sSup (Set.range fun t => ‖q1 t‖) *
        sSup (Set.range fun t => ‖q2 t‖) :=
  Hudson.lemma_5_1_mahler_product_inequality N q1 q2 hq1 hq2

theorem lemma_5_2_spherical_nikolskii_inequality
    (M : ℕ) (P : Sphere2 → ℂ) (hP : IsSphericalPoly M P) :
    sSup (Set.range fun n : Sphere2 => ‖P n‖) ≤
      ((M : ℝ) + 1) ^ 2 * sphereNormIntegral (fun n' => ‖P n'‖) := by
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨n, rfl⟩
  exact Hudson.lemma_5_2_spherical_nikolskii_inequality M P hP n

theorem theorem_1_2_quantitative_wigner_negativity
    (twoJ : ℕ) (htwoJ : 0 < twoJ)
    (Δ : Sphere2 → SpinOp twoJ) (hΔ : IsSphericalSWKernel twoJ Δ)
    (ψ : SpinHilbert twoJ) (hψ : ‖ψ‖ = 1) :
    wignerNegativity Δ ψ ≥ negativityLB twoJ ∧
    -sInf (Set.range (wignerPureReal Δ ψ)) ≥ pointwiseNegLB twoJ := by
  obtain ⟨h1, n, hn⟩ := Hudson.theorem_1_2_quantitative_wigner_negativity twoJ htwoJ Δ hΔ ψ hψ
  have hbdd : BddBelow (Set.range (wignerPureReal Δ ψ)) :=
    (isCompact_range (Hudson.wignerFn_rankOneProj_continuous hΔ ψ)).bddBelow
  exact ⟨h1, le_trans hn (neg_le_neg (csInf_le hbdd ⟨n, rfl⟩))⟩

theorem corollary_5_3_mixed_state_purity_threshold
    (twoJ : ℕ) (htwoJ : 0 < twoJ)
    (Δ : Sphere2 → SpinOp twoJ) (hΔ : IsSphericalSWKernel twoJ Δ)
    (ρ : SpinOp twoJ) (hρ : IsDensityOp ρ) :
    (maxEigenvalue ρ hρ > 1 - epsJ twoJ →
      sInf (Set.range (wignerMixedReal Δ ρ)) < 0) ∧
    (((ρ * ρ).trace).re > 1 - 2 * epsJ twoJ * (1 - epsJ twoJ) →
      sInf (Set.range (wignerMixedReal Δ ρ)) < 0) := by
  have hcont : Continuous (wignerMixedReal Δ ρ) := by
    obtain ⟨P, _, hP⟩ := hΔ.poly_deg ρ
    have hcontP : ∀ Q : MvPolynomial (Fin 3) ℂ,
        Continuous (fun n : Sphere2 ↦ MvPolynomial.eval (fun i ↦ (n.1 i : ℂ)) Q) := by
      have hcoord : ∀ k : Fin 3, Continuous (fun n : Sphere2 ↦ (n.1 k : ℂ)) := fun k ↦
        Complex.continuous_ofReal.comp ((EuclideanSpace.proj k).continuous.comp continuous_subtype_val)
      intro Q
      induction Q using MvPolynomial.induction_on with
      | C a => simp only [MvPolynomial.eval_C]; exact continuous_const
      | add p q ihp ihq => simp only [map_add]; exact ihp.add ihq
      | mul_X p k ihp => simp only [map_mul, MvPolynomial.eval_X]; exact ihp.mul (hcoord k)
    have hEq : wignerMixedReal Δ ρ = fun n ↦ (MvPolynomial.eval (fun i ↦ (n.1 i : ℂ)) P).re := by
      funext n; unfold wignerMixedReal; rw [hP n]
    rw [hEq]
    exact Complex.continuous_re.comp (hcontP P)
  have hbdd : BddBelow (Set.range (wignerMixedReal Δ ρ)) := (isCompact_range hcont).bddBelow
  have hbase := Hudson.corollary_5_3_mixed_state_purity_threshold twoJ htwoJ Δ hΔ ρ hρ
  constructor
  · intro hlmax
    have hherm : ρ.IsHermitian := hρ.1.isHermitian
    let b := hherm.eigenvectorBasis
    let ev : Fin (twoJ + 1) → ℝ := hherm.eigenvalues
    obtain ⟨k0, _, hk0⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty ev
    have hnorm : ‖b k0‖ = 1 := b.orthonormal.1 k0
    have heig : ρ *ᵥ (b k0).ofLp = (ev k0 : ℂ) • (b k0).ofLp := by
      simpa [b, ev] using hherm.mulVec_eigenvectorBasis k0
    have hsum_norm : ∑ r : Fin (twoJ + 1), star (b k0 r) * b k0 r = 1 := by
      have hsq : ‖b k0‖ ^ 2 = 1 := by rw [hnorm, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hsq
      have hre : (∑ r : Fin (twoJ + 1), star (b k0 r) * b k0 r) =
          ((∑ r : Fin (twoJ + 1), ‖b k0 r‖ ^ 2 : ℝ) : ℂ) := by
        push_cast; refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [hre, hsq, Complex.ofReal_one]
    have hexp : expectVal ρ (b k0) = (ev k0 : ℂ) := by
      unfold expectVal
      have hrow : ∀ r, ∑ c, star (b k0 r) * ρ r c * b k0 c =
          star (b k0 r) * (ρ *ᵥ (b k0).ofLp) r := fun r ↦ by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ by ring
      simp_rw [hrow, heig, Pi.smul_apply, smul_eq_mul]
      calc ∑ r, star (b k0 r) * ((ev k0 : ℂ) * b k0 r)
          = (ev k0 : ℂ) * ∑ r, star (b k0 r) * b k0 r := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ by ring
        _ = (ev k0 : ℂ) := by rw [hsum_norm, mul_one]
    have hre_ev : (expectVal ρ (b k0)).re = ev k0 := by rw [hexp, Complex.ofReal_re]
    have hgt : (expectVal ρ (b k0)).re > 1 - epsJ twoJ := by
      rw [hre_ev, ← hk0]; exact hlmax
    obtain ⟨n, hn⟩ := hbase.1 ⟨b k0, hnorm, hgt⟩
    exact lt_of_le_of_lt (csInf_le hbdd ⟨n, rfl⟩) hn
  · intro hpur
    obtain ⟨n, hn⟩ := hbase.2 hpur
    exact lt_of_le_of_lt (csInf_le hbdd ⟨n, rfl⟩) hn

theorem lemma_6_1_spin1_normal_form :
    (∀ ψ : SpinHilbert 2, ‖ψ‖ = 1 →
      ∃! α : ℝ, α ∈ Set.Icc 0 (Real.pi / 4) ∧ IsSU2EquivSpin1 ψ (psiAlpha α)) ∧
    (∀ (α : ℝ), α ∈ Set.Icc 0 (Real.pi / 4) →
      ∀ (u : ℝ), u ∈ Set.Icc (-1 : ℝ) 1 → ∀ (φ : ℝ),
        wignerPureReal canonicalSpin1Kernel (psiAlpha α) (spherePtS2 u φ) =
          spin1A (Real.sin (2 * α)) u +
          spin1B (Real.sin (2 * α)) u * Real.cos (2 * φ)) :=
  Hudson.lemma_6_1_spin1_normal_form

theorem lemma_6_2_azimuthal_functional :
    (∀ A B : ℝ, 0 ≤ B → phiAzimuthal A B = max (-A) 0 + phiAzimuthal |A| B) ∧
    (∀ B : ℝ, 0 ≤ B → ConvexOn ℝ Set.univ (fun A => phiAzimuthal A B)) ∧
    (∀ A : ℝ, MonotoneOn (fun B => phiAzimuthal A B) (Set.Ici 0)) ∧
    (∀ x B : ℝ, 0 < B → x ∈ Set.Icc 0 B →
      phiAzimuthal x B = (1 / Real.pi) * (Real.sqrt (B ^ 2 - x ^ 2) - x * Real.arccos (x / B)) ∧
      phiAzimuthal x B ≥ (B - x) ^ 2 / (Real.pi * B)) :=
  Hudson.lemma_6_2_azimuthal_functional

theorem theorem_1_3_spin1_coherent_minimality
    (ψ : SpinHilbert 2) (hψ : ‖ψ‖ = 1) :
    wignerNegativity canonicalSpin1Kernel ψ ≥ spin1MinNegativity ∧
    (wignerNegativity canonicalSpin1Kernel ψ = spin1MinNegativity ↔ IsSpin1Coherent ψ) :=
  Hudson.theorem_1_3_spin1_coherent_minimality ψ hψ

theorem lemma_7_1_casimir_eigenfunction
    {G Gss : Type*} [Group G] [TopologicalSpace G]
    [Group Gss] [TopologicalSpace Gss] [MeasurableSpace Gss]
    {d : ℕ} (hd : 2 ≤ d) (π : UnitaryRep G d)
    (S : SemisimpleCoverData G Gss d π) :
    (∀ U : Submodule ℂ (EuclideanSpace ℂ (Fin d)),
      (∀ (h : Gss) (v : EuclideanSpace ℂ (Fin d)),
        v ∈ U → WithLp.toLp 2 (fun r => ∑ c, π.toFun (S.p h) r c * v c) ∈ U) →
      U = ⊥ ∨ U = ⊤) ∧
    (∃ h : Gss, π.toFun (S.p h) ≠ 1) ∧
    (∃ lam : ℝ, 0 < lam ∧
      ∀ (ψ : EuclideanSpace ℂ (Fin d)), ‖ψ‖ = 1 →
        expectVal (π.toFun (S.p 1)) ψ = 1 ∧
        ∀ h : Gss,
          S.lap.laplacian (fun h' => expectVal (π.toFun (S.p h')) ψ) h +
            (lam : ℂ) * expectVal (π.toFun (S.p h)) ψ = 0) :=
  ⟨Hudson.piTilde_irred_of_center_cover (by omega) π S,
   Hudson.piTilde_nontrivial_of_dim_ge_two hd π S,
   Hudson.lemma_7_1_casimir_eigenfunction hd π S⟩

theorem theorem_1_4_universal_compact_hudson_a
    {G Gss : Type*} [Group G] [TopologicalSpace G]
    [Group Gss] [TopologicalSpace Gss] [MeasurableSpace Gss]
    {d : ℕ} (hd : 2 ≤ d) (π : UnitaryRep G d)
    (S : SemisimpleCoverData G Gss d π)
    (ψ : EuclideanSpace ℂ (Fin d)) (hψ : ‖ψ‖ = 1) :
    ∃ g : G, g ∈ commutator G ∧ expectVal (π.toFun g) ψ = 0 :=
  Hudson.theorem_1_4_universal_compact_hudson_a hd π S ψ hψ

theorem theorem_1_4_universal_compact_hudson_b
    {G Gss M : Type*} [Group G] [TopologicalSpace G]
    [Group Gss] [TopologicalSpace Gss] [MeasurableSpace Gss]
    [TopologicalSpace M] [MeasurableSpace M] [MulAction G M]
    {d : ℕ} (hd : 2 ≤ d) (π : UnitaryRep G d)
    (S : SemisimpleCoverData G Gss d π)
    (K : GeneralSWKernel G M d π)
    (ψ : EuclideanSpace ℂ (Fin d)) (hψ : ‖ψ‖ = 1) :
    sInf (Set.range fun x : M => (expectVal (K.Δ x) ψ).re) < 0 := by
  haveI := K.compactM
  have hcont : Continuous (fun x : M ↦ (expectVal (K.Δ x) ψ).re) := by
    refine Complex.continuous_re.comp ?_
    unfold expectVal
    exact continuous_finset_sum _ fun r _ ↦
      continuous_finset_sum _ fun c _ ↦
        (continuous_const.mul (K.continuous_Δ r c)).mul continuous_const
  have hbdd : BddBelow (Set.range fun x : M ↦ (expectVal (K.Δ x) ψ).re) :=
    (isCompact_range hcont).bddBelow
  obtain ⟨x, hx⟩ := Hudson.theorem_1_4_universal_compact_hudson_b hd π S K ψ hψ
  exact lt_of_le_of_lt (csInf_le hbdd ⟨x, rfl⟩) hx

end HudsonChallenge
