/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import ChallengeDefs
import Hudson.Basic
import Hudson.Kernels
import Hudson.KernelsProp22
import Hudson.KernelsExhaustive
import Hudson.Example41Spin1
import Hudson.ZeroLocus
import Hudson.ZeroLocusSphere
import Hudson.Spin1Theorem
import Hudson.Quantitative
import Hudson.CompactLie
import Hudson.SU2Group
import Hudson.SU2Laplacian
import Hudson.SU2SphereSW

/-!
# Concrete Non-Vacuity & Small-Case Sanity Checks

Verifies that both the concrete spherical theorems and all 4 abstract theorems
(`lemma_3_1_zero_locus_riemannian`, `lemma_7_1_casimir_eigenfunction`,
`theorem_1_4_universal_compact_hudson_a`, `theorem_1_4_universal_compact_hudson_b`)
are non-vacuous by instantiating them on `G = Gss = SU(2)`, `M = S²`, `d = 2`,
`π = su2FundRep`, and `Δ = spinHalfKernel 1`.
-/

open scoped Matrix BigOperators

namespace Hudson

private lemma norm_dickeBasis_sanity (twoJ : ℕ) (k : Fin (twoJ + 1)) :
    ‖dickeBasis twoJ k‖ = 1 := by
  have hsq : ‖dickeBasis twoJ k‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ i : Fin (twoJ + 1), ‖dickeBasis twoJ k i‖ ^ 2 = if i = k then 1 else 0 := by
      intro i; by_cases hik : i = k <;> simp [dickeBasis, hik]
    simp_rw [hterm]
    simp
  nlinarith [norm_nonneg (dickeBasis twoJ k)]

/-- Non-vacuity check: the spin-1/2 canonical kernel `Δ_{1/2}^{(+)}` is a valid
`SU(2)`-covariant self-dual Stratonovich–Weyl kernel and yields exact negativity
`(2 - √3) / (2 √3)` on the spin-up basis state `|1/2, +1/2⟩`. -/
example : IsSphericalSWKernel 1 (spinHalfKernel 1) ∧
    wignerNegativity (spinHalfKernel 1) (dickeBasis 1 1) =
      (2 - Real.sqrt 3) / (2 * Real.sqrt 3) := by
  refine ⟨proposition_2_2_sw_kernel_exists.2.1, ?_⟩
  apply example_4_1_qubit_wigner_negativity 1 (Or.inl rfl) (dickeBasis 1 1)
  exact norm_dickeBasis_sanity 1 1

/-- Non-vacuity check: the spin-1 coherent state `|1, 1⟩ = psiAlpha 0` satisfies
`IsSpin1Coherent` and achieves the exact minimum negativity `spin1MinNegativity`. -/
example : IsSpin1Coherent (psiAlpha 0) ∧
    wignerNegativity canonicalSpin1Kernel (psiAlpha 0) = spin1MinNegativity := by
  have hnorm : ‖psiAlpha 0‖ = 1 := by
    have h : psiAlpha 0 = dickeBasis 2 2 := by simp [psiAlpha]
    rw [h]; exact norm_dickeBasis_sanity 2 2
  have hcoh : IsSpin1Coherent (psiAlpha 0) := by
    refine ⟨hnorm, ezS2, fun r ↦ ?_⟩
    have hdot : spinDotJ 2 ezS2.1 = spinJz 2 := by
      unfold spinDotJ; simp [ezS2, mkVec3]
    rw [hdot]
    fin_cases r <;> simp [psiAlpha, dickeBasis, spinJz, spinM] <;> norm_num
  exact ⟨hcoh, (theorem_1_3_spin1_coherent_minimality (psiAlpha 0) hnorm).2.mpr hcoh⟩

/-- Non-vacuity check: quantitative lower bounds `negativityLB` and `pointwiseNegLB`
are strictly positive for every `twoJ > 0`. -/
example (twoJ : ℕ) : 0 < negativityLB twoJ ∧ 0 < pointwiseNegLB twoJ := by
  unfold negativityLB pointwiseNegLB
  constructor <;> positivity

/-- Concrete witness check: the degree-1 spherical harmonic `P(x, y, z) = z` vanishes
on `S²` as guaranteed by `lemma_3_1_zero_locus_sphere`. -/
example : ∃ n0 : Sphere2,
    MvPolynomial.eval (fun i ↦ (n0.1 i : ℂ)) (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ) = 0 := by
  refine lemma_3_1_zero_locus_sphere 1 le_rfl (MvPolynomial.X 2) ?_ ?_ ?_
  · exact MvPolynomial.isHomogeneous_X ℂ (2 : Fin 3)
  · unfold mvLaplacian3; simp [MvPolynomial.pderiv_X]
  · exact MvPolynomial.X_ne_zero (2 : Fin 3)

/-- Non-vacuity witness for **Lemma 7.1** (`lemma_7_1_casimir_eigenfunction`) on
`G = Gss = SU(2)` with the 2-dimensional fundamental representation `su2FundRep`. -/
example : ∃ lam : ℝ, 0 < lam ∧
    ∀ (ψ : EuclideanSpace ℂ (Fin 2)), ‖ψ‖ = 1 →
      expectVal (su2FundRep.toFun (su2SemisimpleCover.p 1)) ψ = 1 ∧
      ∀ h : SU2,
        su2SemisimpleCover.lap.laplacian (fun h' ↦ expectVal (su2FundRep.toFun (su2SemisimpleCover.p h')) ψ) h +
          (lam : ℂ) * expectVal (su2FundRep.toFun (su2SemisimpleCover.p h)) ψ = 0 :=
  lemma_7_1_casimir_eigenfunction (le_refl 2) su2FundRep su2SemisimpleCover

/-- Non-vacuity witness for **Lemma 3.1 (general closed Riemannian manifold)**
(`lemma_3_1_zero_locus_riemannian`) on `M = SU(2) ≅ S³`: the matrix coefficient
`h ↦ ⟨e₁, π(h) e₁⟩` of `su2FundRep` is a nonzero `su2Laplacian`-eigenfunction with
strictly positive eigenvalue and therefore vanishes at some `h₀ ∈ SU(2)`. -/
example : ∃ h0 : SU2, expectVal (su2FundRep.toFun h0) (dickeBasis 1 1) = 0 := by
  obtain ⟨lam, hlam_pos, heig⟩ :=
    lemma_7_1_casimir_eigenfunction (le_refl 2) su2FundRep su2SemisimpleCover
  refine lemma_3_1_zero_locus_riemannian su2Laplacian
    (f := fun h ↦ expectVal (su2FundRep.toFun h) (dickeBasis 1 1))
    (lam := lam) (su2_matrix_coeff_smooth (dickeBasis 1 1)) ?_ hlam_pos
    (heig (dickeBasis 1 1) (norm_dickeBasis_sanity 1 1)).2
  refine ⟨1, ?_⟩
  rw [su2FundRep.map_one']
  have h1 : expectVal (1 : SpinOp 1) (dickeBasis 1 1) = 1 := by
    unfold expectVal; simp [dickeBasis, Fin.sum_univ_two]
  rw [h1]; exact one_ne_zero

/-- Non-vacuity witness for **Theorem 1.4(a)** (`theorem_1_4_universal_compact_hudson_a`)
on `G = Gss = SU(2)`, `d = 2`, `π = su2FundRep`, `|ψ⟩ = |1/2, +1/2⟩`. -/
example : ∃ g : SU2, g ∈ commutator SU2 ∧
    expectVal (su2FundRep.toFun g) (dickeBasis 1 1) = 0 :=
  theorem_1_4_universal_compact_hudson_a (le_refl 2) su2FundRep su2SemisimpleCover
    (dickeBasis 1 1) (norm_dickeBasis_sanity 1 1)

/-- Non-vacuity witness for **Theorem 1.4(b)** (`theorem_1_4_universal_compact_hudson_b`)
on `G = Gss = SU(2)`, `M = S²`, `d = 2`, `π = su2FundRep`, `Δ = spinHalfKernel 1`,
`|ψ⟩ = |1/2, +1/2⟩`. -/
example : ∃ x : Sphere2,
    (expectVal (su2SphereSWKernel.Δ x) (dickeBasis 1 1)).re < 0 :=
  theorem_1_4_universal_compact_hudson_b (le_refl 2) su2FundRep su2SemisimpleCover
    su2SphereSWKernel (dickeBasis 1 1) (norm_dickeBasis_sanity 1 1)

end Hudson
