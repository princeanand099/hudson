# Module Inventory

30 library modules under `Hudson/`, together with standalone comparator modules under `comparator/`.

| Module | Contents |
|---|---|
| `Hudson/Basic.lean` | Spin-$j$ generator algebra, Hermiticity, Casimir identity, `spinRot` unitarity and Rodrigues covariance, `spinPiRot` parity |
| `Hudson/SphereIntegral.lean` | Spherical surface integrals (`sphereNormIntegral`, `sphereMuIntegral`) and $\mathrm{SO}(3)$ rotational invariance |
| `Hudson/RotHelpers.lean` | Helper lemmas for Euler-angle factorizations and $\mathrm{SU}(2)$ conjugation identities |
| `Hudson/PiRotation.lean` | Equatorial $\pi$-rotation averaging identity (`lemma_3_2_equatorial_pi_rotation_average`) |
| `Hudson/ZeroLocus.lean` | Global continuous phase lift, proved polar smoothness and polar Laplacian identity (`smooth_polar_of_laplacian`, `polar_laplacian_of_laplacian`), conservation law $\operatorname{div}_M(r^2 \nabla_M \alpha) = 0$, and `lemma_3_1_zero_locus_riemannian` |
| `Hudson/SphereHarmonicLaplacian.lean` | Spherical Laplacian identities for homogeneous harmonic polynomials on $S^2$ |
| `Hudson/ZeroLocusSphereSteps.lean` | Polar phase lift, periodicity, and integration-by-parts steps on $S^2$ |
| `Hudson/ZeroLocusSphere.lean` | Concrete spherical zero-locus theorem (`lemma_3_1_zero_locus_sphere`) |
| `Hudson/KernelsPoly.lean` | Discrete Chebyshev polynomials and multipole diagonal spectral coefficients |
| `Hudson/KernelsTensors.lean` | Adjoint Casimir decomposition and irreducible spherical tensor operators $T_{lm}^{(j)}$ |
| `Hudson/KernelsSWProof.lean` | Verification of Hermiticity, normalization, $\mathrm{SU}(2)$-covariance, traciality, and polynomiality for $\Delta_j^{(\epsilon)}$ |
| `Hudson/Kernels.lean` | Explicit spin-$1/2$ and spin-$1$ kernels and qubit Wigner negativity (`example_4_1_qubit_wigner_negativity`) |
| `Hudson/KernelsProp22.lean` | Injective family of $2^{2j}$ self-dual kernels and explicit low-spin witnesses (`proposition_2_2_sw_kernel_exists`) |
| `Hudson/KernelsExhaustive.lean` | Minimal-hypothesis exhaustiveness classification of all $2^{2j}$ $\mathrm{SU}(2)$-covariant self-dual kernels on $S^2$ (`spherical_sw_kernel_exhaustive_of_minimal`, `spherical_sw_kernel_exhaustive`) |
| `Hudson/PiRotationOrthog.lean` | Half-integer oddness/IVT and integer-spin zero-locus + equatorial averaging (`proposition_3_3_universal_pi_rotation_orthogonality`) |
| `Hudson/SphericalHudson.lean` | Baire category and polynomial identity argument on $S^2$ (`theorem_1_1_spherical_hudson`) |
| `Hudson/Example41Spin1.lean` | Global minimum $(10 - 4\sqrt{10})/30 < 0$ of $W_{|1,1\rangle}$ at $u = -1/\sqrt{5}$ (`example_4_1_spin1_coherent_minimum`) |
| `Hudson/HarmonicBounds.lean` | Algebraic lift, Mahler measure multiplicativity, and Jensen's formula (`lemma_5_1_mahler_product_inequality`) |
| `Hudson/Legendre.lean` | Legendre polynomials, uniform bound $|P_l(u)| \le 1$, and 1D Legendre Nikolskii bound (`poly_nikolskii_one`) |
| `Hudson/SphericalNikolskii.lean` | $\mathrm{SO}(3)$-invariance, azimuthal averaging, and 1D Legendre Nikolskii bound yielding `lemma_5_2_spherical_nikolskii_inequality` |
| `Hudson/Quantitative.lean` | Great-circle Mahler--Nikolskii chain (`theorem_1_2_quantitative_wigner_negativity`) and mixed-state purity threshold (`corollary_5_3_mixed_state_purity_threshold`) |
| `Hudson/Spin1NormalForm.lean` | $\mathrm{SO}(3)$ Cartesian normal form and Fourier expansion $W_s(u,\phi) = A_s(u) + B_s(u)\cos(2\phi)$ (`lemma_6_1_spin1_normal_form`) |
| `Hudson/Spin1Minimality.lean` | Azimuthal functional $\Phi(A,B)$ decomposition, convexity, monotonicity, and quadratic lower bound (`lemma_6_2_azimuthal_functional`) |
| `Hudson/Spin1Theorem.lean` | Two-regime lower bound on $N(s)$ and uniqueness of coherent-state minimizers (`theorem_1_3_spin1_coherent_minimality`) |
| `Hudson/CompactLie.lean` | Semisimple cover reduction, Schur's lemma, proved matrix-coefficient Casimir identity (`laplacian_matrix_coeff_of_cover`), real-analytic chart identity theorem, `lemma_7_1_casimir_eigenfunction`, and `theorem_1_4_universal_compact_hudson_a`/`b` |
| `Hudson/SU2Group.lean` | Concrete $\mathrm{SU}(2) \cong S^3$ group structure, topology, and fundamental representation `su2FundRep` |
| `Hudson/SU2Laplacian.lean` | Concrete `ClosedRiemannianLaplacian SU2` and `SemisimpleCoverData SU2 SU2 2 su2FundRep` |
| `Hudson/SU2SphereSW.lean` | Concrete real-analytic chart atlas on $S^2$ and `GeneralSWKernel SU2 Sphere2 2 su2FundRep` |
| `Hudson/SanityChecks.lean` | Non-vacuity instantiations of all abstract theorems on $\mathrm{SU}(2)$, $\mathrm{U}(1) \times \mathrm{SU}(2)$, and $S^2$ |
| `Hudson/AuditAxioms.lean` | Standalone `#print axioms` audit for all 18 locked comparator declarations |
