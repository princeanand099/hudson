# External Axioms

The `Hudson` library introduces no custom axioms. Every theorem in `comparator/Solution.lean` depends only on the three standard axioms of Lean 4's logic:

- `propext`
- `Classical.choice`
- `Quot.sound`

Verify locally with:

```bash
lake env lean Hudson/AuditAxioms.lean
lake comparator
```

## Abstract Geometric Interfaces and Non-Vacuity

All 14 concrete spherical locked declarations (Theorems 1.1, 1.2, 1.3, Corollary 5.3, Proposition 2.2, Lemma 3.1 on $S^2$, Lemma 3.2, Proposition 3.3, Example 4.1 for qubit and spin-$1$, Lemmas 5.1--5.2, and Lemmas 6.1--6.2) are formalized unconditionally directly on `Sphere2` and `SpinHilbert twoJ`.

The four abstract differential-geometric and Lie-theoretic theorems (`lemma_3_1_zero_locus_riemannian`, `lemma_7_1_casimir_eigenfunction`, `theorem_1_4_universal_compact_hudson_a`, `theorem_1_4_universal_compact_hudson_b`) are parameterized over three primitive structures in `comparator/ChallengeDefs.lean`:

- `ClosedRiemannianLaplacian M`: primitive differential-operator calculus (`laplacianR`, `gradInner`, Leibniz/chain/composition rules, and Green's divergence identity) on a closed, connected, simply connected topological measure space (from which polar smoothness `smooth_polar_of_laplacian` and the polar Laplacian identity `polar_laplacian_of_laplacian` are proved inside `Hudson/ZeroLocus.lean`).
- `SemisimpleCoverData G Gss d π`: compact semisimple universal cover $p : G_{\mathrm{ss}} \to [G, G] \subset G$ with decomposition $G = Z(G)_0 \cdot [G, G]$, exponential map, and $\mathrm{Ad}$-invariant basis (from which irreducibility and nontriviality of $\tilde{\pi}$, skew-Hermiticity of generators, Casimir commutation, and the matrix-coefficient Casimir eigenfunction identity `laplacian_matrix_coeff_of_cover` are proved inside `Hudson/CompactLie.lean`).
- `GeneralSWKernel G M d π`: $G$-covariant self-dual Stratonovich--Weyl kernel with a real-analytic chart atlas on $M$ (from which the real-analytic identity theorem is proved inside `Hudson/CompactLie.lean`).

Non-vacuity of all three structures and all four abstract theorems is formally witnessed in `Hudson/SU2Group.lean`, `Hudson/SU2Laplacian.lean`, `Hudson/SU2SphereSW.lean`, and `Hudson/SanityChecks.lean` for both the semisimple group $G = G_{\mathrm{ss}} = \mathrm{SU}(2)$ and the non-semisimple reductive product $G = \mathrm{U}(1) \times \mathrm{SU}(2)$ with $M = S^2$ and the fundamental representation `su2FundRep` ($d = 2$).
