/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Solution

/-!
# Dependency Audit for *Hudson's Theorem on Compact Phase Spaces*

Prints the kernel dependencies of all 17 locked comparator declarations in
`comparator/Solution.lean` together with the two Lemma 7.1(i) declarations in
`Hudson/CompactLie.lean`. Every declaration depends strictly on the standard Lean
foundations `[propext, Classical.choice, Quot.sound]`.
-/

#print axioms HudsonChallenge.proposition_2_2_sw_kernel_exists
#print axioms HudsonChallenge.lemma_3_1_zero_locus_riemannian
#print axioms HudsonChallenge.lemma_3_1_zero_locus_sphere
#print axioms HudsonChallenge.lemma_3_2_equatorial_pi_rotation_average
#print axioms HudsonChallenge.proposition_3_3_universal_pi_rotation_orthogonality
#print axioms HudsonChallenge.theorem_1_1_spherical_hudson
#print axioms HudsonChallenge.example_4_1_qubit_wigner_negativity
#print axioms HudsonChallenge.lemma_5_1_mahler_product_inequality
#print axioms HudsonChallenge.lemma_5_2_spherical_nikolskii_inequality
#print axioms HudsonChallenge.theorem_1_2_quantitative_wigner_negativity
#print axioms HudsonChallenge.corollary_5_3_mixed_state_purity_threshold
#print axioms HudsonChallenge.lemma_6_1_spin1_normal_form
#print axioms HudsonChallenge.lemma_6_2_azimuthal_functional
#print axioms HudsonChallenge.theorem_1_3_spin1_coherent_minimality
#print axioms HudsonChallenge.lemma_7_1_casimir_eigenfunction
#print axioms HudsonChallenge.theorem_1_4_universal_compact_hudson_a
#print axioms HudsonChallenge.theorem_1_4_universal_compact_hudson_b

-- Lemma 7.1(i) (irreducibility and nontriviality on the semisimple cover)
#print axioms Hudson.piTilde_irred_of_center_cover
#print axioms Hudson.piTilde_nontrivial_of_dim_ge_two
