# Proof Path

Dependency order of the Lean 4 formalization in `Hudson/`:

1. **Foundations (`Hudson/Basic.lean`, `Hudson/SphereIntegral.lean`, `Hudson/PiRotation.lean`, `Hudson/RotHelpers.lean`)**:
   - Spin-`j` generator algebra, Hermiticity, Casimir identity, `spinRot` unitarity and Rodrigues covariance, `spinPiRot` parity.
   - Spherical integration (`sphereNormIntegral`, `sphereMuIntegral`), `SO(3)` invariance, and equatorial π-rotation average (`lemma_3_2_equatorial_pi_rotation_average`).
2. **Zero-Locus Theorems (`Hudson/ZeroLocus.lean`, `Hudson/SphereHarmonicLaplacian.lean`, `Hudson/ZeroLocusSphereSteps.lean`, `Hudson/ZeroLocusSphere.lean`)**:
   - Global continuous phase lift via `SimplyConnectedSpace` + `LocallyPathConnectedSpace`, derivation of the conservation law `div_M(r² ∇_M α) = 0` (Eq. 3.1) and `∫_M r² |∇_M α|² = 0` from primitive differential operators (`laplacianR`, `gradInner`, `polar_laplacian`, `div_mul_grad_integral_zero`), proving `lemma_3_1_zero_locus_riemannian`.
   - Concrete `S²` polar phase lift, periodicity, and integration by parts (`lemma_3_1_zero_locus_sphere`).
3. **Spherical Kernels & Spherical Hudson (`Hudson/Kernels.lean`, `Hudson/KernelsPoly.lean`, `Hudson/KernelsTensors.lean`, `Hudson/KernelsSWProof.lean`, `Hudson/KernelsProp22.lean`, `Hudson/KernelsExhaustive.lean`, `Hudson/Example41Spin1.lean`, `Hudson/PiRotationOrthog.lean`, `Hudson/SphericalHudson.lean`)**:
   - Discrete Chebyshev polynomials, adjoint Casimir tensor decomposition, injective `2^{2j}` kernel family (`proposition_2_2_sw_kernel_exists`), exhaustiveness of the `2^{2j}` kernels on `S²` (`spherical_sw_kernel_exhaustive`), exact qubit negativity (`example_4_1_qubit_wigner_negativity`), and spin-1 coherent-state global minimum (`example_4_1_spin1_coherent_minimum`).
   - Universal π-rotation orthogonality (`proposition_3_3_universal_pi_rotation_orthogonality`) and Baire category + polynomial identity on `S²` (`theorem_1_1_spherical_hudson`).
4. **Quantitative Bounds (`Hudson/HarmonicBounds.lean`, `Hudson/Legendre.lean`, `Hudson/SphericalNikolskii.lean`, `Hudson/Quantitative.lean`)**:
   - Mahler product inequality via Jensen's formula (`lemma_5_1_mahler_product_inequality`) and Legendre reproducing kernel bound (`lemma_5_2_spherical_nikolskii_inequality`).
   - Quantitative negativity lower bounds (`theorem_1_2_quantitative_wigner_negativity`) and mixed-state purity thresholds (`corollary_5_3_mixed_state_purity_threshold`).
5. **Spin-1 Coherent-State Minimality (`Hudson/Spin1Minimality.lean`, `Hudson/Spin1NormalForm.lean`, `Hudson/Spin1Theorem.lean`)**:
   - Azimuthal functional `Φ(A, B)` decomposition, convexity, monotonicity, and quadratic lower bound (`lemma_6_2_azimuthal_functional`).
   - `SO(3)` Cartesian normal form (`lemma_6_1_spin1_normal_form`) and two-regime lower bound with equality characterization (`theorem_1_3_spin1_coherent_minimality`).
6. **Compact Lie Groups (`Hudson/CompactLie.lean`)**:
   - Derivation of `piTilde_irred`, `piTilde_nontrivial` (Lemma 7.1(i)), skew-Hermitian generators, and Casimir commutation/positivity (Lemma 7.1(ii)) from primitive representation and adjoint-orthogonality data (`lemma_7_1_casimir_eigenfunction`).
   - Real-analytic identity theorem `analytic_identity_of_charts` from an analytic chart atlas, universal orthogonality (`theorem_1_4_universal_compact_hudson_a`), and universal compact Hudson theorem (`theorem_1_4_universal_compact_hudson_b`).
7. **Concrete Non-Vacuity Witnesses (`Hudson/SU2Group.lean`, `Hudson/SU2Laplacian.lean`, `Hudson/SU2SphereSW.lean`, `Hudson/SanityChecks.lean`)**:
   - Concrete compact simply connected `SU(2) ≅ S³`, right-invariant volume measure `su2Vol`, left-invariant orthonormal vector fields `L_k`, Green's divergence theorem (`su2Laplacian`, `su2SemisimpleCover`), invariant sphere measure `sphere2Mu` + real-analytic hemisphere atlas (`su2SphereSWKernel`), and end-to-end instantiations of all 4 abstract theorems in `Hudson/SanityChecks.lean`.
8. **Integration & Audit (`Hudson.lean`, `comparator/Solution.lean`, `Hudson/AuditAxioms.lean`)**:
   - Root aggregator, exact 17 locked comparator declarations, and `#print axioms` audit.
