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
    sInf (Set.range (wignerPureReal Δ ψ)) < 0 := by
  obtain ⟨n, hn⟩ := Hudson.theorem_1_1_spherical_hudson twoJ htwoJ Δ hΔ ψ hψ
  have hbdd : BddBelow (Set.range (wignerPureReal Δ ψ)) :=
    (isCompact_range (Hudson.wignerFn_rankOneProj_continuous hΔ ψ)).bddBelow
  exact lt_of_le_of_lt (csInf_le hbdd ⟨n, rfl⟩) hn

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
      rw [hre_ev]; simpa [maxEigenvalue, ev, hherm, hk0] using hlmax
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
