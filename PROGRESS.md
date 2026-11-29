# Formalization Progress

All 17 locked declarations in `comparator/Challenge.lean` are proved in `Hudson/` and exposed in `comparator/Solution.lean` with zero `sorry`s and zero custom axioms, together with primitive-operator refactors of the three abstract structures (`ClosedRiemannianLaplacian`, `SemisimpleCoverData`, `GeneralSWKernel`), concrete `SU(2)` / `S²` non-vacuity witnesses, Proposition 2.2 exhaustiveness, and the spin-1 coherent-state minimum of Example 4.1.

| # | Manuscript Result | Locked Declaration | Module | Status |
|---|---|---|---|---|
| 1 | Proposition 2.2 | `HudsonChallenge.proposition_2_2_sw_kernel_exists` | `Hudson/KernelsProp22.lean` | Proved |
| 2 | Lemma 3.1 (Riemannian) | `HudsonChallenge.lemma_3_1_zero_locus_riemannian` | `Hudson/ZeroLocus.lean` | Proved |
| 3 | Lemma 3.1 (`S²`) | `HudsonChallenge.lemma_3_1_zero_locus_sphere` | `Hudson/ZeroLocusSphere.lean` | Proved |
| 4 | Lemma 3.2 | `HudsonChallenge.lemma_3_2_equatorial_pi_rotation_average` | `Hudson/PiRotation.lean` | Proved |
| 5 | Proposition 3.3 | `HudsonChallenge.proposition_3_3_universal_pi_rotation_orthogonality` | `Hudson/PiRotationOrthog.lean` | Proved |
| 6 | Theorem 1.1 | `HudsonChallenge.theorem_1_1_spherical_hudson` | `Hudson/SphericalHudson.lean` | Proved |
| 7 | Example 4.1 (qubit) | `HudsonChallenge.example_4_1_qubit_wigner_negativity` | `Hudson/Kernels.lean` | Proved |
| 8 | Lemma 5.1 | `HudsonChallenge.lemma_5_1_mahler_product_inequality` | `Hudson/HarmonicBounds.lean` | Proved |
| 9 | Lemma 5.2 | `HudsonChallenge.lemma_5_2_spherical_nikolskii_inequality` | `Hudson/SphericalNikolskii.lean` | Proved |
| 10 | Theorem 1.2 | `HudsonChallenge.theorem_1_2_quantitative_wigner_negativity` | `Hudson/Quantitative.lean` | Proved |
| 11 | Corollary 5.3 | `HudsonChallenge.corollary_5_3_mixed_state_purity_threshold` | `Hudson/Quantitative.lean` | Proved |
| 12 | Lemma 6.1 | `HudsonChallenge.lemma_6_1_spin1_normal_form` | `Hudson/Spin1NormalForm.lean` | Proved |
| 13 | Lemma 6.2 | `HudsonChallenge.lemma_6_2_azimuthal_functional` | `Hudson/Spin1Minimality.lean` | Proved |
| 14 | Theorem 1.3 | `HudsonChallenge.theorem_1_3_spin1_coherent_minimality` | `Hudson/Spin1Theorem.lean` | Proved |
| 15 | Lemma 7.1 | `HudsonChallenge.lemma_7_1_casimir_eigenfunction` | `Hudson/CompactLie.lean` | Proved |
| 16 | Theorem 1.4(a) | `HudsonChallenge.theorem_1_4_universal_compact_hudson_a` | `Hudson/CompactLie.lean` | Proved |
| 17 | Theorem 1.4(b) | `HudsonChallenge.theorem_1_4_universal_compact_hudson_b` | `Hudson/CompactLie.lean` | Proved |

## Additional Formalized Results & Non-Vacuity Witnesses

| Result | Declaration | Module | Status |
|---|---|---|---|
| Remark p. 7 (Exhaustiveness of `2^{2j}` kernels on `S²`) | `Hudson.spherical_sw_kernel_exhaustive` | `Hudson/KernelsExhaustive.lean` | Proved |
| Example 4.1 (spin-1 coherent minimum `(10 - 4√10)/30`) | `Hudson.example_4_1_spin1_coherent_minimum` | `Hudson/Example41Spin1.lean` | Proved |
| Concrete `ClosedRiemannianLaplacian SU2` | `Hudson.su2Laplacian` | `Hudson/SU2Laplacian.lean` | Proved |
| Concrete `SemisimpleCoverData SU2 SU2 2 su2FundRep` | `Hudson.su2SemisimpleCover` | `Hudson/SU2Laplacian.lean` | Proved |
| Concrete `GeneralSWKernel SU2 Sphere2 2 su2FundRep` | `Hudson.su2SphereSWKernel` | `Hudson/SU2SphereSW.lean` | Proved |
| End-to-end non-vacuity checks (all 4 abstract theorems) | `Hudson/SanityChecks.lean` | `Hudson/SanityChecks.lean` | Verified |
