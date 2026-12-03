# Hudson's Theorem on Compact Phase Spaces

Prince Anand · November 2026

We prove that no pure spin-$j$ state ($j \in \tfrac{1}{2}\mathbb{N}$) has a nonnegative spherical Wigner function under any $\mathrm{SU}(2)$-covariant self-dual Stratonovich--Weyl kernel. Combining a zero-locus lemma for complex Laplace--Beltrami eigenfunctions on closed simply connected Riemannian manifolds with an equatorial $\pi$-rotation averaging identity, we obtain universal $\pi$-rotation orthogonality in $\mathrm{SU}(2)$, quantitative integrated and pointwise lower bounds on spherical Wigner negativity via Mahler's product inequality and a spherical Nikolskii inequality, a mixed-state purity threshold, unique spin-coherent-state minimality for $j = 1$, and a general Hudson theorem for all compact connected Lie groups.

## Manuscript

- **PDF**: [`Sphericalhudsontheorem.pdf`](Sphericalhudsontheorem.pdf)
- **LaTeX source**: [`sphericalhudsontheorem.tex`](sphericalhudsontheorem.tex)

## Lean formalization

The repository formalizes the results of the manuscript in Lean 4 (`v4.35.0`, pinned in `lean-toolchain`), with Mathlib4 and `leanprover/comparator` pinned in `lakefile.toml`.

| Manuscript Result | Lean Declaration | Module |
|---|---|---|
| Proposition 2.2 & Remark p. 7 (Family & exhaustiveness of $2^{2j}$ self-dual kernels) | `HudsonChallenge.proposition_2_2_sw_kernel_exists` | `Hudson/KernelsProp22.lean`, `Hudson/KernelsExhaustive.lean` |
| Lemma 3.1 (Zero-locus lemma, Riemannian manifolds) | `HudsonChallenge.lemma_3_1_zero_locus_riemannian` | `Hudson/ZeroLocus.lean` |
| Lemma 3.1 (Zero-locus lemma, homogeneous harmonics on $S^2$) | `HudsonChallenge.lemma_3_1_zero_locus_sphere` | `Hudson/ZeroLocusSphere.lean` |
| Lemma 3.2 (Equatorial $\pi$-rotation averaging identity) | `HudsonChallenge.lemma_3_2_equatorial_pi_rotation_average` | `Hudson/PiRotation.lean` |
| Proposition 3.3 (Universal $\pi$-rotation orthogonality) | `HudsonChallenge.proposition_3_3_universal_pi_rotation_orthogonality` | `Hudson/PiRotationOrthog.lean` |
| Theorem 1.1 (Spherical Hudson theorem) | `HudsonChallenge.theorem_1_1_spherical_hudson` | `Hudson/SphericalHudson.lean` |
| Example 4.1 (Qubit Wigner negativity, Bloch vector & negative cap) | `HudsonChallenge.example_4_1_qubit_wigner_negativity` | `Hudson/Kernels.lean` |
| Example 4.1 (Spin-1 coherent minimum) | `HudsonChallenge.example_4_1_spin1_coherent_minimum` | `Hudson/Example41Spin1.lean` |
| Lemma 5.1 (Mahler product inequality) | `HudsonChallenge.lemma_5_1_mahler_product_inequality` | `Hudson/HarmonicBounds.lean` |
| Lemma 5.2 (Spherical Nikolskii $L^\infty$--$L^1$ inequality) | `HudsonChallenge.lemma_5_2_spherical_nikolskii_inequality` | `Hudson/SphericalNikolskii.lean` |
| Theorem 1.2 (Quantitative Wigner negativity bounds) | `HudsonChallenge.theorem_1_2_quantitative_wigner_negativity` | `Hudson/Quantitative.lean` |
| Corollary 5.3 (Mixed-state purity threshold) | `HudsonChallenge.corollary_5_3_mixed_state_purity_threshold` | `Hudson/Quantitative.lean` |
| Lemma 6.1 (Spin-1 normal form and Wigner function) | `HudsonChallenge.lemma_6_1_spin1_normal_form` | `Hudson/Spin1NormalForm.lean` |
| Lemma 6.2 (Azimuthal negativity functional $\Phi$) | `HudsonChallenge.lemma_6_2_azimuthal_functional` | `Hudson/Spin1Minimality.lean` |
| Theorem 1.3 (Spin-1 coherent-state minimality) | `HudsonChallenge.theorem_1_3_spin1_coherent_minimality` | `Hudson/Spin1Theorem.lean` |
| Lemma 7.1 (Casimir eigenfunction on semisimple cover) | `HudsonChallenge.lemma_7_1_casimir_eigenfunction` | `Hudson/CompactLie.lean` |
| Theorem 1.4(a) (Orthogonalizing element in $[G,G]$) | `HudsonChallenge.theorem_1_4_universal_compact_hudson_a` | `Hudson/CompactLie.lean` |
| Theorem 1.4(b) (Universal compact-phase-space Hudson theorem) | `HudsonChallenge.theorem_1_4_universal_compact_hudson_b` | `Hudson/CompactLie.lean` |

## Setup

```bash
git clone https://github.com/princeanand099/hudson.git
cd hudson
lake exe cache get
lake build Hudson Solution
```

## Verification

```bash
lake env lean Hudson/AuditAxioms.lean
lake comparator
```

Or run `./scripts/verify.sh`. The axiom audit prints `#print axioms` for all 18 locked declarations and confirms they depend only on the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The `lake comparator` check verifies that the 18 standalone theorem statements in `comparator/Challenge.lean` are proved by `comparator/Solution.lean` against the locked definitions in `comparator/ChallengeDefs.lean`.

## Repository Documentation

- [`PROOF-PATH.md`](PROOF-PATH.md): End-to-end dependency structure of the formalization.
- [`PROGRESS.md`](PROGRESS.md): Inventory of all 30 library modules under `Hudson/`.
- [`EXTERNAL-AXIOMS.md`](EXTERNAL-AXIOMS.md): Axiom audit and summary of abstract geometric interfaces and concrete $\mathrm{SU}(2)$, $\mathrm{U}(1) \times \mathrm{SU}(2)$, and $S^2$ instantiations.
- [`ATTRIBUTION.md`](ATTRIBUTION.md) and [`CITATION.cff`](CITATION.cff): Authorship and citation metadata.

## Scope of Abstract Interfaces

All 14 concrete spherical locked results—including the main Spherical Hudson Theorem (**Theorem 1.1**), Quantitative Wigner Negativity Bounds (**Theorem 1.2**), Spin-1 Coherent-State Minimality (**Theorem 1.3**), **Corollary 5.3**, and all supporting results in Sections 2–6—are proved directly from Lean core and Mathlib4 without any abstract geometric or Lie-theoretic interfaces.

Only the four general-manifold and compact-Lie-group extensions (**Lemma 3.1 (Riemannian manifolds)**, **Lemma 7.1**, and **Theorem 1.4(a)–(b)**) are stated over explicit primitive interfaces defined in `comparator/ChallengeDefs.lean` (`ClosedRiemannianLaplacian`, `SemisimpleCoverData`, and `GeneralSWKernel`), because closed-manifold Riemannian volume/divergence theory and compact Lie group structure theory (reductive decomposition, Weyl's theorem, and bi-invariant Casimir Laplacians) are not yet in Mathlib4 (`v4.35.0`). Polar smoothness, the polar Laplacian identity (`smooth_polar_of_laplacian`, `polar_laplacian_of_laplacian`), and the matrix-coefficient Casimir eigenfunction identity (`laplacian_matrix_coeff_of_cover`) are proved directly from primitive calculus rules inside `Hudson/ZeroLocus.lean` and `Hudson/CompactLie.lean`. These interfaces do not affect the proofs of the concrete spherical theorems, and non-vacuous concrete instantiations on $S^2$, $\mathrm{SU}(2)$, and $\mathrm{U}(1) \times \mathrm{SU}(2)$ are verified in `Hudson/SanityChecks.lean` (see [`EXTERNAL-AXIOMS.md`](EXTERNAL-AXIOMS.md)).

## Citation

```bibtex
@misc{Anand2026Hudson,
  author = {Anand, Prince},
  title  = {Hudson's Theorem on Compact Phase Spaces},
  year   = {2026},
  month  = nov,
  url    = {https://github.com/princeanand099/hudson}
}
```
