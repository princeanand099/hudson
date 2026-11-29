# Hudson's Theorem on Compact Phase Spaces (Lean 4)

Formalization of *Hudson's Theorem on Compact Phase Spaces* (Prince Anand, November 2026) in Lean 4 (`v4.35.0`) and Mathlib (`v4.35.0`).

## Scope

All 17 locked declarations in `comparator/Challenge.lean` (verified 1-to-1 by `lake comparator` against `comparator/Solution.lean` and `comparator.json`):

1. **Proposition 2.2 & Remark p. 7** (`proposition_2_2_sw_kernel_exists`, `spherical_sw_kernel_exhaustive`): injective and exhaustive family of `2^{2j}` `SU(2)`-covariant self-dual Stratonovich–Weyl kernels for every `2j > 0`, plus explicit `spinHalfKernel (±1)` and `canonicalSpin1Kernel`.
2. **Lemma 3.1** (`lemma_3_1_zero_locus_riemannian`, `lemma_3_1_zero_locus_sphere`): zero-locus theorem for complex Laplace–Beltrami eigenfunctions on closed, connected, simply connected Riemannian manifolds (deriving Eq. 3.1 and `∫_M r² |∇_M α|² = 0` from primitive differential operators), plus its concrete specialization to homogeneous harmonic polynomials on `S²`.
3. **Lemma 3.2 & Proposition 3.3** (`lemma_3_2_equatorial_pi_rotation_average`, `proposition_3_3_universal_pi_rotation_orthogonality`): equatorial π-rotation averaging identity and universal π-rotation orthogonality in `SU(2)`.
4. **Theorem 1.1 & Example 4.1** (`theorem_1_1_spherical_hudson`, `example_4_1_qubit_wigner_negativity`, `example_4_1_spin1_coherent_minimum`): spherical Hudson theorem (`min_{n ∈ S²} W_ψ(n) < 0` for all pure states), exact qubit negativity `(2 - √3) / (2 √3)`, and spin-1 coherent-state global minimum `(10 - 4√10)/30 < 0` at `u = -1/√5`.
5. **Lemmas 5.1–5.2, Theorem 1.2 & Corollary 5.3** (`lemma_5_1_mahler_product_inequality`, `lemma_5_2_spherical_nikolskii_inequality`, `theorem_1_2_quantitative_wigner_negativity`, `corollary_5_3_mixed_state_purity_threshold`): Mahler product inequality, spherical Nikolskii inequality, quantitative integrated and pointwise negativity lower bounds, and mixed-state purity thresholds.
6. **Lemmas 6.1–6.2 & Theorem 1.3** (`lemma_6_1_spin1_normal_form`, `lemma_6_2_azimuthal_functional`, `theorem_1_3_spin1_coherent_minimality`): spin-1 Cartesian normal form, azimuthal negativity functional bounds, and spin-1 coherent-state minimality `(2/5)((4 - √10)/3)^{3/2}` with equality iff coherent.
7. **Lemma 7.1 & Theorem 1.4(a)–(b)** (`lemma_7_1_casimir_eigenfunction`, `theorem_1_4_universal_compact_hudson_a`, `theorem_1_4_universal_compact_hudson_b`): Casimir eigenfunction positivity on semisimple universal covers (deriving `piTilde_irred`, `piTilde_nontrivial`, skew-Hermiticity, and Casimir commutation from primitive representation data), real-analytic chart identity theorem, universal orthogonality in `[G, G]`, and universal Hudson theorem on compact connected homogeneous phase spaces.
8. **Concrete Non-Vacuity Witnesses** (`Hudson/SU2Group.lean`, `Hudson/SU2Laplacian.lean`, `Hudson/SU2SphereSW.lean`, `Hudson/SanityChecks.lean`): concrete instances of `ClosedRiemannianLaplacian SU2`, `SemisimpleCoverData SU2 SU2 2 su2FundRep`, and `GeneralSWKernel SU2 Sphere2 2 su2FundRep`, applying all 4 abstract theorems end-to-end.

## Verification

```bash
lake exe cache get
lake build Hudson Solution
lake env lean Hudson/AuditAxioms.lean
lake comparator
```

Or run `./scripts/verify.sh`. All 17 locked declarations depend strictly on `[propext, Classical.choice, Quot.sound]` with zero `sorry`s and zero custom axioms.
