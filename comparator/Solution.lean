/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import ChallengeDefs
import Hudson

/-!
# Comparator Solution for *Hudson's Theorem on Compact Phase Spaces*

Proves all 17 locked declarations in `comparator/Challenge.lean` directly from the
`Hudson` library with complete proofs and standard Lean foundations
`[propext, Quot.sound, Classical.choice]`.
-/

open scoped Matrix BigOperators
open Hudson

namespace HudsonChallenge

theorem proposition_2_2_sw_kernel_exists :
    (∀ (twoJ : ℕ), 0 < twoJ →
      ∃ Δ : SignVector twoJ → Sphere2 → SpinOp twoJ,
        Function.Injective Δ ∧ ∀ ε, IsSphericalSWKernel twoJ (Δ ε)) ∧
    IsSphericalSWKernel 1 (spinHalfKernel 1) ∧
    IsSphericalSWKernel 1 (spinHalfKernel (-1)) ∧
    IsSphericalSWKernel 2 canonicalSpin1Kernel :=
  Hudson.proposition_2_2_sw_kernel_exists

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
    ∃ n : Sphere2, wignerPureReal Δ ψ n < 0 :=
  Hudson.theorem_1_1_spherical_hudson twoJ htwoJ Δ hΔ ψ hψ

theorem example_4_1_qubit_wigner_negativity
    (s : ℝ) (hs : s = 1 ∨ s = -1)
    (ψ : SpinHilbert 1) (hψ : ‖ψ‖ = 1) :
    wignerNegativity (spinHalfKernel s) ψ = (2 - Real.sqrt 3) / (2 * Real.sqrt 3) :=
  Hudson.example_4_1_qubit_wigner_negativity s hs ψ hψ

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
    ∀ n : Sphere2, ‖P n‖ ≤ ((M : ℝ) + 1) ^ 2 * sphereNormIntegral (fun n' => ‖P n'‖) :=
  Hudson.lemma_5_2_spherical_nikolskii_inequality M P hP

theorem theorem_1_2_quantitative_wigner_negativity
    (twoJ : ℕ) (htwoJ : 0 < twoJ)
    (Δ : Sphere2 → SpinOp twoJ) (hΔ : IsSphericalSWKernel twoJ Δ)
    (ψ : SpinHilbert twoJ) (hψ : ‖ψ‖ = 1) :
    wignerNegativity Δ ψ ≥ negativityLB twoJ ∧
    ∃ n : Sphere2, -wignerPureReal Δ ψ n ≥ pointwiseNegLB twoJ :=
  Hudson.theorem_1_2_quantitative_wigner_negativity twoJ htwoJ Δ hΔ ψ hψ

theorem corollary_5_3_mixed_state_purity_threshold
    (twoJ : ℕ) (htwoJ : 0 < twoJ)
    (Δ : Sphere2 → SpinOp twoJ) (hΔ : IsSphericalSWKernel twoJ Δ)
    (ρ : SpinOp twoJ) (hρ : IsDensityOp ρ) :
    ((∃ ψ : SpinHilbert twoJ, ‖ψ‖ = 1 ∧ (expectVal ρ ψ).re > 1 - epsJ twoJ) →
      ∃ n : Sphere2, wignerMixedReal Δ ρ n < 0) ∧
    (((ρ * ρ).trace).re > 1 - 2 * epsJ twoJ * (1 - epsJ twoJ) →
      ∃ n : Sphere2, wignerMixedReal Δ ρ n < 0) :=
  Hudson.corollary_5_3_mixed_state_purity_threshold twoJ htwoJ Δ hΔ ρ hρ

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
    ∃ lam : ℝ, 0 < lam ∧
      ∀ (ψ : EuclideanSpace ℂ (Fin d)), ‖ψ‖ = 1 →
        expectVal (π.toFun (S.p 1)) ψ = 1 ∧
        ∀ h : Gss,
          S.lap.laplacian (fun h' => expectVal (π.toFun (S.p h')) ψ) h +
            (lam : ℂ) * expectVal (π.toFun (S.p h)) ψ = 0 :=
  Hudson.lemma_7_1_casimir_eigenfunction hd π S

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
    ∃ x : M, (expectVal (K.Δ x) ψ).re < 0 :=
  Hudson.theorem_1_4_universal_compact_hudson_b hd π S K ψ hψ

end HudsonChallenge
