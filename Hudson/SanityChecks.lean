/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import ChallengeDefs
import Hudson.Basic
import Hudson.Kernels
import Hudson.KernelsProp22
import Hudson.ZeroLocusSphere
import Hudson.Spin1Theorem

/-!
# Concrete Non-Vacuity & Small-Case Sanity Checks

Verifies that the formalized definitions and main theorems are non-vacuous and match
concrete small-spin evaluations (`j = 1/2`, `j = 1`, and quantitative lower-bound positivity).
-/

open scoped Matrix BigOperators

namespace Hudson

private lemma dickeBasis_norm_one (twoJ : ℕ) (k : Fin (twoJ + 1)) : ‖dickeBasis twoJ k‖ = 1 := by
  have hsq : ‖dickeBasis twoJ k‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single k]
    · simp [dickeBasis]
    · intro i _ hi; simp [dickeBasis, hi, hi.symm]
    · intro h; exact absurd (Finset.mem_univ k) h
  nlinarith [norm_nonneg (dickeBasis twoJ k)]

/-- Non-vacuity check: the spin-1/2 canonical kernel `Δ_{1/2}^{(+)}` is a valid
`SU(2)`-covariant self-dual Stratonovich–Weyl kernel and yields exact negativity
`(2 - √3) / (2 √3)` on the spin-up basis state `|1/2, +1/2⟩`. -/
example : IsSphericalSWKernel 1 (spinHalfKernel 1) ∧
    wignerNegativity (spinHalfKernel 1) (dickeBasis 1 1) =
      (2 - Real.sqrt 3) / (2 * Real.sqrt 3) := by
  refine ⟨proposition_2_2_sw_kernel_exists.2.1, ?_⟩
  exact example_4_1_qubit_wigner_negativity 1 (Or.inl rfl) (dickeBasis 1 1) (dickeBasis_norm_one 1 1)

/-- Non-vacuity check: the spin-1 coherent state `|1, 1⟩ = psiAlpha 0` satisfies
`IsSpin1Coherent` and achieves the exact minimum negativity `spin1MinNegativity`. -/
example : IsSpin1Coherent (psiAlpha 0) ∧
    wignerNegativity canonicalSpin1Kernel (psiAlpha 0) = spin1MinNegativity := by
  have hnorm : ‖psiAlpha 0‖ = 1 := by
    have h : psiAlpha 0 = dickeBasis 2 2 := by simp [psiAlpha]
    rw [h]; exact dickeBasis_norm_one 2 2
  have hcoh : IsSpin1Coherent (psiAlpha 0) := by
    refine ⟨hnorm, ezS2, fun r ↦ ?_⟩
    have hdot : spinDotJ 2 ezS2.1 = spinJz 2 := by
      unfold spinDotJ; simp [ezS2, mkVec3]
    rw [hdot]
    fin_cases r <;> simp [psiAlpha, dickeBasis, spinJz, spinM] <;> norm_num
  exact ⟨hcoh, (theorem_1_3_spin1_coherent_minimality (psiAlpha 0) hnorm).2.mpr hcoh⟩

/-- Non-vacuity check: quantitative lower bounds `negativityLB` and `pointwiseNegLB`
are strictly positive for every `twoJ`. -/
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

end Hudson
