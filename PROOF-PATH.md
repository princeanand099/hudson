# Proof Path

Dependency order of the Lean 4 formalization in `Hudson/`:

1. **Foundations (`Hudson/Basic.lean`, `Hudson/SphereIntegral.lean`, `Hudson/PiRotation.lean`, `Hudson/RotHelpers.lean`)**:
   - Spin-`j` generator algebra, Hermiticity, Casimir identity, `spinRot` unitarity and Rodrigues covariance, `spinPiRot` parity.
   - Spherical integration (`sphereNormIntegral`, `sphereMuIntegral`), `SO(3)` invariance, and equatorial π-rotation average (`lemma_3_2_equatorial_pi_rotation_average`).
2. **Zero-Locus Theorems (`Hudson/ZeroLocus.lean`, `Hudson/SphereHarmonicLaplacian.lean`, `Hudson/ZeroLocusSphereSteps.lean`, `Hudson/ZeroLocusSphere.lean`)**:
   - Global phase lift and polar energy identity on closed simply connected Riemannian manifolds (`lemma_3_1_zero_locus_riemannian`).
   - Concrete `S²` polar phase lift, periodicity, and integration by parts (`lemma_3_1_zero_locus_sphere`).
3. **Spherical Kernels & Spherical Hudson (`Hudson/Kernels.lean`, `Hudson/KernelsPoly.lean`, `Hudson/KernelsTensors.lean`, `Hudson/KernelsSWProof.lean`, `Hudson/KernelsProp22.lean`, `Hudson/PiRotationOrthog.lean`, `Hudson/SphericalHudson.lean`)**:
   - Discrete Chebyshev polynomials, adjoint Casimir tensor decomposition, injective `2^{2j}` kernel family (`proposition_2_2_sw_kernel_exists`), and exact qubit negativity (`example_4_1_qubit_wigner_negativity`).
   - Universal π-rotation orthogonality (`proposition_3_3_universal_pi_rotation_orthogonality`) and Baire category + polynomial identity on `S²` (`theorem_1_1_spherical_hudson`).
4. **Quantitative Bounds (`Hudson/HarmonicBounds.lean`, `Hudson/Legendre.lean`, `Hudson/SphericalNikolskii.lean`, `Hudson/Quantitative.lean`)**:
   - Mahler product inequality via Jensen's formula (`lemma_5_1_mahler_product_inequality`) and Legendre reproducing kernel bound (`lemma_5_2_spherical_nikolskii_inequality`).
   - Quantitative negativity lower bounds (`theorem_1_2_quantitative_wigner_negativity`) and mixed-state purity thresholds (`corollary_5_3_mixed_state_purity_threshold`).
5. **Spin-1 Coherent-State Minimality (`Hudson/Spin1Minimality.lean`, `Hudson/Spin1NormalForm.lean`, `Hudson/Spin1Theorem.lean`)**:
   - Azimuthal functional `Φ(A, B)` decomposition, convexity, monotonicity, and quadratic lower bound (`lemma_6_2_azimuthal_functional`).
   - `SO(3)` Cartesian normal form (`lemma_6_1_spin1_normal_form`) and two-regime lower bound with equality characterization (`theorem_1_3_spin1_coherent_minimality`).
6. **Compact Lie Groups (`Hudson/CompactLie.lean`)**:
   - Schur's lemma and skew-Hermitian Casimir positivity (`lemma_7_1_casimir_eigenfunction`), universal orthogonality (`theorem_1_4_universal_compact_hudson_a`), and universal compact Hudson theorem (`theorem_1_4_universal_compact_hudson_b`).
7. **Integration & Audit (`Hudson.lean`, `Hudson/SanityChecks.lean`, `comparator/Solution.lean`, `Hudson/AuditAxioms.lean`)**:
   - Root aggregator, concrete non-vacuity checks, exact 17 locked comparator declarations, and `#print axioms` audit.
