/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import ChallengeDefs
import Hudson.Basic
import Hudson.Kernels
import Hudson.KernelsProp22
import Hudson.KernelsExhaustive
import Hudson.Example41Spin1
import Hudson.ZeroLocus
import Hudson.ZeroLocusSphere
import Hudson.Spin1Theorem
import Hudson.Quantitative
import Hudson.CompactLie
import Hudson.SU2Group
import Hudson.SU2Laplacian
import Hudson.SU2SphereSW

/-!
# Concrete Non-Vacuity & Small-Case Sanity Checks

Verifies that both the concrete spherical theorems and all 4 abstract theorems
(`lemma_3_1_zero_locus_riemannian`, `lemma_7_1_casimir_eigenfunction`,
`theorem_1_4_universal_compact_hudson_a`, `theorem_1_4_universal_compact_hudson_b`)
are non-vacuous by instantiating them on `G = Gss = SU(2)` (as well as `G = U(1) × SU(2)`
with nontrivial center `U(1) × {1}` and non-identity `p : SU(2) ↪ U(1) × SU(2)`),
`M = S²`, `d = 2`, `π = su2FundRep`, and `Δ = spinHalfKernel 1`.
-/

open scoped Matrix BigOperators commutatorElement

namespace Hudson

private lemma norm_dickeBasis_sanity (twoJ : ℕ) (k : Fin (twoJ + 1)) :
    ‖dickeBasis twoJ k‖ = 1 := by
  have hsq : ‖dickeBasis twoJ k‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ i : Fin (twoJ + 1), ‖dickeBasis twoJ k i‖ ^ 2 = if i = k then 1 else 0 := by
      intro i; by_cases hik : i = k <;> simp [dickeBasis, hik]
    simp_rw [hterm]
    simp
  nlinarith [norm_nonneg (dickeBasis twoJ k)]

/-- Non-vacuity check: the spin-1/2 canonical kernel `Δ_{1/2}^{(+)}` is a valid
`SU(2)`-covariant self-dual Stratonovich–Weyl kernel and yields exact negativity
`(2 - √3) / (2 √3)` on the spin-up basis state `|1/2, +1/2⟩`. -/
example : IsSphericalSWKernel 1 (spinHalfKernel 1) ∧
    wignerNegativity (spinHalfKernel 1) (dickeBasis 1 1) =
      (2 - Real.sqrt 3) / (2 * Real.sqrt 3) := by
  refine ⟨proposition_2_2_sw_kernel_exists.2.1, ?_⟩
  apply example_4_1_qubit_wigner_negativity 1 (Or.inl rfl) (dickeBasis 1 1)
  exact norm_dickeBasis_sanity 1 1

/-- Non-vacuity check: the spin-1 coherent state `|1, 1⟩ = psiAlpha 0` satisfies
`IsSpin1Coherent` and achieves the exact minimum negativity `spin1MinNegativity`. -/
example : IsSpin1Coherent (psiAlpha 0) ∧
    wignerNegativity canonicalSpin1Kernel (psiAlpha 0) = spin1MinNegativity := by
  have hnorm : ‖psiAlpha 0‖ = 1 := by
    have h : psiAlpha 0 = dickeBasis 2 2 := by simp [psiAlpha]
    rw [h]; exact norm_dickeBasis_sanity 2 2
  have hcoh : IsSpin1Coherent (psiAlpha 0) := by
    refine ⟨hnorm, ezS2, fun r ↦ ?_⟩
    have hdot : spinDotJ 2 ezS2.1 = spinJz 2 := by
      unfold spinDotJ; simp [ezS2, mkVec3]
    rw [hdot]
    fin_cases r <;> simp [psiAlpha, dickeBasis, spinJz, spinM] <;> norm_num
  exact ⟨hcoh, (theorem_1_3_spin1_coherent_minimality (psiAlpha 0) hnorm).2.mpr hcoh⟩

/-- Non-vacuity check: quantitative lower bounds `negativityLB` and `pointwiseNegLB`
are strictly positive for every `twoJ > 0`. -/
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

/-- Non-vacuity witness for **Lemma 7.1** (`lemma_7_1_casimir_eigenfunction`) on
`G = Gss = SU(2)` with the 2-dimensional fundamental representation `su2FundRep`. -/
example : ∃ lam : ℝ, 0 < lam ∧
    ∀ (ψ : EuclideanSpace ℂ (Fin 2)), ‖ψ‖ = 1 →
      expectVal (su2FundRep.toFun (su2SemisimpleCover.p 1)) ψ = 1 ∧
      ∀ h : SU2,
        su2SemisimpleCover.lap.laplacian (fun h' ↦ expectVal (su2FundRep.toFun (su2SemisimpleCover.p h')) ψ) h +
          (lam : ℂ) * expectVal (su2FundRep.toFun (su2SemisimpleCover.p h)) ψ = 0 :=
  lemma_7_1_casimir_eigenfunction (le_refl 2) su2FundRep su2SemisimpleCover

/-- Non-vacuity witness for **Lemma 3.1 (general closed Riemannian manifold)**
(`lemma_3_1_zero_locus_riemannian`) on `M = SU(2) ≅ S³`: the matrix coefficient
`h ↦ ⟨e₁, π(h) e₁⟩` of `su2FundRep` is a nonzero `su2Laplacian`-eigenfunction with
strictly positive eigenvalue and therefore vanishes at some `h₀ ∈ SU(2)`. -/
example : ∃ h0 : SU2, expectVal (su2FundRep.toFun h0) (dickeBasis 1 1) = 0 := by
  obtain ⟨lam, hlam_pos, heig⟩ :=
    lemma_7_1_casimir_eigenfunction (le_refl 2) su2FundRep su2SemisimpleCover
  refine lemma_3_1_zero_locus_riemannian su2Laplacian
    (f := fun h ↦ expectVal (su2FundRep.toFun h) (dickeBasis 1 1))
    (lam := lam) (su2_matrix_coeff_smooth (dickeBasis 1 1)) ?_ hlam_pos
    (heig (dickeBasis 1 1) (norm_dickeBasis_sanity 1 1)).2
  refine ⟨1, ?_⟩
  rw [su2FundRep.map_one']
  have h1 : expectVal (1 : SpinOp 1) (dickeBasis 1 1) = 1 := by
    unfold expectVal; simp [dickeBasis, Fin.sum_univ_two]
  rw [h1]; exact one_ne_zero

/-- Non-vacuity witness for **Theorem 1.4(a)** (`theorem_1_4_universal_compact_hudson_a`)
on `G = Gss = SU(2)`, `d = 2`, `π = su2FundRep`, `|ψ⟩ = |1/2, +1/2⟩`. -/
example : ∃ g : SU2, g ∈ commutator SU2 ∧
    expectVal (su2FundRep.toFun g) (dickeBasis 1 1) = 0 :=
  theorem_1_4_universal_compact_hudson_a (le_refl 2) su2FundRep su2SemisimpleCover
    (dickeBasis 1 1) (norm_dickeBasis_sanity 1 1)

/-- Non-vacuity witness for **Theorem 1.4(b)** (`theorem_1_4_universal_compact_hudson_b`)
on `G = Gss = SU(2)`, `M = S²`, `d = 2`, `π = su2FundRep`, `Δ = spinHalfKernel 1`,
`|ψ⟩ = |1/2, +1/2⟩`. -/
example : ∃ x : Sphere2,
    (expectVal (su2SphereSWKernel.Δ x) (dickeBasis 1 1)).re < 0 :=
  theorem_1_4_universal_compact_hudson_b (le_refl 2) su2FundRep su2SemisimpleCover
    su2SphereSWKernel (dickeBasis 1 1) (norm_dickeBasis_sanity 1 1)

/-! ### Genuine Lie-Algebra Integration on `SU(2)` and Nontrivial-Center `U(1) × SU(2)` Witness -/

/-- Entrywise `C²` smoothness of `su2FundRep`. -/
lemma su2_fundRep_entry_smooth (r c : Fin 2) :
    su2IsSmoothC (fun h : SU2 ↦ su2FundRep.toFun h r c) := by
  have hnorm_inv : ContDiffOn ℝ 2 (fun x : Vec4 ↦ ‖x‖⁻¹) {x : Vec4 | x ≠ 0} :=
    (contDiffOn_id.norm ℝ fun _ hx ↦ hx).inv fun _ hx ↦ norm_ne_zero_iff.mpr hx
  have hcoord : ∀ i : Fin 4, ContDiffOn ℝ 2 (fun x : Vec4 ↦ (‖x‖⁻¹ • x) i) {x : Vec4 | x ≠ 0} := by
    intro i
    have hsmul : ContDiffOn ℝ 2 (fun x : Vec4 ↦ ‖x‖⁻¹ • x) {x : Vec4 | x ≠ 0} :=
      hnorm_inv.smul contDiffOn_id
    exact (EuclideanSpace.proj i).contDiff.contDiffOn.comp hsmul (Set.mapsTo_univ _ _)
  have hc : ∀ i : Fin 4, ContDiffOn ℝ 2 (fun x : Vec4 ↦ ((‖x‖⁻¹ • x) i : ℂ)) {x : Vec4 | x ≠ 0} :=
    fun i ↦ Complex.ofRealCLM.contDiff.contDiffOn.comp (hcoord i) (Set.mapsTo_univ _ _)
  have hmat : ContDiffOn ℝ 2 (fun x : Vec4 ↦ su2FundMat (‖x‖⁻¹ • x) r c) {x : Vec4 | x ≠ 0} := by
    fin_cases r <;> fin_cases c <;>
      simp only [su2FundMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one]
    · exact (hc 0).add ((hc 3).mul contDiffOn_const)
    · exact (hc 2).sub ((hc 1).mul contDiffOn_const)
    · exact (hc 2).neg.sub ((hc 1).mul contDiffOn_const)
    · exact (hc 0).sub ((hc 3).mul contDiffOn_const)
  refine hmat.congr fun x hx ↦ ?_
  rw [su2ExtC_of_ne_zero _ hx]
  rfl

/-- Genuine Lie-algebra integration on `SU(2)`: for ANY smooth unitary representation
`π : SU2 → U(ℂᵈ)` whose derivatives along the three one-parameter subgroups `su2ExpMap k`
vanish at `t = 0`, `π` is identically trivial on `SU(2)`. -/
lemma su2_rep_trivial_of_gen_zero {d : ℕ} (π : UnitaryRep SU2 d)
    (gen : Fin 3 → Matrix (Fin d) (Fin d) ℂ)
    (hsmooth : ∀ r c : Fin d, su2IsSmoothC (fun h : SU2 ↦ π.toFun h r c))
    (hderiv : ∀ k : Fin 3, HasDerivAt (fun t : ℝ ↦ π.toFun (su2ExpMap k t)) (gen k) 0)
    (hzero : ∀ k : Fin 3, gen k = 0) :
    ∀ h : SU2, π.toFun h = 1 := by
  intro h; ext r c
  have hre_smooth : su2IsSmoothR (fun h' : SU2 ↦ (π.toFun h' r c).re) := by
    refine (Complex.reCLM.contDiff.contDiffOn.comp (hsmooth r c) (Set.mapsTo_univ _ _)).congr
      fun x hx ↦ ?_
    have hx' : x ≠ 0 := hx
    simp [su2ExtR, su2ExtC, hx']
  have him_smooth : su2IsSmoothR (fun h' : SU2 ↦ (π.toFun h' r c).im) := by
    refine (Complex.imCLM.contDiff.contDiffOn.comp (hsmooth r c) (Set.mapsTo_univ _ _)).congr
      fun x hx ↦ ?_
    have hx' : x ≠ 0 := hx
    simp [su2ExtR, su2ExtC, hx']
  have hderiv_rc : ∀ (h' : SU2) (k : Fin 3),
      HasDerivAt (fun t : ℝ ↦ π.toFun (h' * su2ExpMap k t) r c) 0 0 := by
    intro h' k
    have hdk : ∀ a b : Fin d,
        HasDerivAt (fun t : ℝ ↦ π.toFun (su2ExpMap k t) a b) (gen k a b) 0 :=
      fun a b ↦ hasDerivAt_pi.mp (hasDerivAt_pi.mp (hderiv k) a) b
    have heq : (fun t : ℝ ↦ π.toFun (h' * su2ExpMap k t) r c) =
        fun t : ℝ ↦ ∑ a : Fin d, π.toFun h' r a * π.toFun (su2ExpMap k t) a c := by
      ext t; rw [π.map_mul', Matrix.mul_apply]
    have hsum : (∑ a : Fin d, π.toFun h' r a * gen k a c) = 0 := by
      simp [hzero k]
    rw [heq, ← hsum]
    exact HasDerivAt.fun_sum fun a _ ↦ (hdk a c).const_mul (π.toFun h' r a)
  obtain ⟨cr, hcr⟩ := su2_const_of_gradNormSq_zero hre_smooth fun h' ↦ by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have h0 : su2DerivR k (fun q : SU2 ↦ (π.toFun q r c).re) h' = 0 := by
      simpa [su2DerivR, Function.comp_def] using
        (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (hderiv_rc h' k)).deriv
    simp [h0]
  obtain ⟨ci, hci⟩ := su2_const_of_gradNormSq_zero him_smooth fun h' ↦ by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have h0 : su2DerivR k (fun q : SU2 ↦ (π.toFun q r c).im) h' = 0 := by
      simpa [su2DerivR, Function.comp_def] using
        (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (hderiv_rc h' k)).deriv
    simp [h0]
  have h1 : π.toFun h r c = π.toFun 1 r c :=
    Complex.ext (by rw [hcr h, hcr 1]) (by rw [hci h, hci 1])
  rw [h1, π.map_one']

/-- Irreducible 2-dimensional unitary representation of `G = Circle × SU2` (nontrivial center
`Z(G) ⊇ Circle × {1}` and non-identity semisimple cover `p : SU2 ↪ Circle × SU2`). -/
noncomputable def u1xSU2Rep : UnitaryRep (Circle × SU2) 2 where
  toFun g := (g.1 : ℂ) • su2FundRep.toFun g.2
  map_one' := by simp [su2FundRep.map_one']
  map_mul' a b := by
    simp [su2FundRep.map_mul', Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]
  unitary' g := by
    have hnorm : (g.1 : ℂ) * star (g.1 : ℂ) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp
    have hnorm' : star (g.1 : ℂ) * (g.1 : ℂ) = 1 := by rw [mul_comm, hnorm]
    constructor
    · rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        (su2FundRep.unitary' g.2).1, hnorm, one_smul]
    · rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        (su2FundRep.unitary' g.2).2, hnorm', one_smul]

/-- Concrete `SemisimpleCoverData` for `G = U(1) × SU(2)` with nontrivial center `U(1) × {1}`,
non-identity cover `p(h) = (1, h)`, and genuine Lie-algebra integration (`su2_rep_trivial_of_gen_zero`). -/
noncomputable def u1xSU2SemisimpleCover :
    SemisimpleCoverData (Circle × SU2) SU2 2 u1xSU2Rep where
  lap := su2Laplacian
  pi_irred := by
    intro U hU
    apply su2FundRep_irred U
    intro h v hv
    have h1 := hU ((1 : Circle), h) v hv
    simpa [u1xSU2Rep] using h1
  p := MonoidHom.inr Circle SU2
  p_mem_commutator h := by
    have hmem : h ∈ commutator SU2 := su2_mem_commutator h
    have hle : Subgroup.map (MonoidHom.inr Circle SU2) (commutator SU2) ≤
        commutator (Circle × SU2) := by
      rw [Subgroup.map_le_iff_le_comap]
      exact Subgroup.commutator_le.mpr fun a _ b _ ↦ by
        change (MonoidHom.inr Circle SU2) ⁅a, b⁆ ∈ commutator (Circle × SU2)
        rw [map_commutatorElement]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    exact hle ⟨h, hmem, rfl⟩
  decomp_center_cover g := by
    refine ⟨(g.1, (1 : SU2)), g.2, ?_, ?_⟩
    · rw [Subgroup.mem_center_iff]
      intro x
      exact Prod.ext (mul_comm x.1 g.1) (by simp)
    · exact Prod.ext (by simp) (by simp)
  dimLie := 3
  expMap := su2ExpMap
  expMap_zero := su2ExpMap_zero
  gen := su2Gen
  hasDerivAt_piTilde_expMap k := by
    simpa [u1xSU2Rep] using hasDerivAt_su2FundRep_expMap k
  adMat := su2AdMat
  adMat_orth := su2AdMat_orth
  ad_conj h k := by
    simpa [u1xSU2Rep] using su2AdMat_conj h k
  matrix_coeff_smooth ψ := by
    change su2IsSmoothC (fun h ↦ expectVal (u1xSU2Rep.toFun (1, h)) ψ)
    simpa [u1xSU2Rep] using su2_matrix_coeff_smooth ψ
  laplacian_matrix_coeff ψ h := by
    have hfn : (fun h' : SU2 ↦ expectVal (u1xSU2Rep.toFun ((MonoidHom.inr Circle SU2) h')) ψ) =
        (fun h' : SU2 ↦ expectVal (su2FundRep.toFun h') ψ) := by
      ext h'; simp [u1xSU2Rep]
    have hval : u1xSU2Rep.toFun ((MonoidHom.inr Circle SU2) h) = su2FundRep.toFun h := by
      simp [u1xSU2Rep]
    rw [hfn, hval]
    exact su2SemisimpleCover.laplacian_matrix_coeff ψ h
  gen_zero_imp_trivial hzero h := by
    simpa [u1xSU2Rep] using
      su2_rep_trivial_of_gen_zero su2FundRep su2Gen su2_fundRep_entry_smooth
        hasDerivAt_su2FundRep_expMap hzero h

/-- Non-vacuity witness for **Lemma 7.1(i)–(ii)** and **Theorem 1.4(a)** on `G = U(1) × SU(2)`
with nontrivial center `U(1) × {1}` and non-identity `p : SU(2) ↪ U(1) × SU(2)`. -/
example :
    IsIrreducibleRep (piTildeRep u1xSU2Rep u1xSU2SemisimpleCover) ∧
    (∃ h : SU2, u1xSU2Rep.toFun (u1xSU2SemisimpleCover.p h) ≠ 1) ∧
    (∃ g : Circle × SU2, g ∈ commutator (Circle × SU2) ∧
      expectVal (u1xSU2Rep.toFun g) (dickeBasis 1 1) = 0) :=
  ⟨piTilde_irred_of_center_cover (by norm_num) u1xSU2Rep u1xSU2SemisimpleCover,
   piTilde_nontrivial_of_dim_ge_two (le_refl 2) u1xSU2Rep u1xSU2SemisimpleCover,
   theorem_1_4_universal_compact_hudson_a (le_refl 2) u1xSU2Rep u1xSU2SemisimpleCover
     (dickeBasis 1 1) (norm_dickeBasis_sanity 1 1)⟩

end Hudson
