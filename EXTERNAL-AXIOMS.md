# External Axioms

Every locked theorem in `comparator/Solution.lean` depends strictly on Lean's three standard logical axioms:

- `propext`
- `Classical.choice`
- `Quot.sound`

Zero custom `axiom` declarations, zero `sorry` / `sorryAx`, and zero compiler-trust axioms (`Lean.ofReduceBool`, `Lean.ofReduceNat`, `Lean.trustCompiler`) are used anywhere in the repository.

## Abstract Interface Hypotheses

For the general Riemannian and compact Lie group results (Lemma 3.1 general form, Lemma 7.1, Theorem 1.4(a), Theorem 1.4(b)), standard Riemannian calculus and compact Lie structure properties are packaged as explicit structure hypotheses in the locked `comparator/ChallengeDefs.lean` (`ClosedRiemannianLaplacian`, `SemisimpleCoverData`, `GeneralSWKernel`) rather than as global axioms. Every concrete spherical result on `S²` (Proposition 2.2, Lemma 3.1 on `S²`, Lemma 3.2, Proposition 3.3, Theorem 1.1, Example 4.1, Lemma 5.1, Lemma 5.2, Theorem 1.2, Corollary 5.3, Lemma 6.1, Lemma 6.2, Theorem 1.3) is proved unconditionally from Lean core and Mathlib alone.
