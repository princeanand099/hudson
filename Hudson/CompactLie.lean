/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import ChallengeDefs
import Hudson.Basic
import Hudson.ZeroLocus

/-!
# Universal Hudson Theorem for Compact Lie Groups (Section 7)

This module proves the results of Section 7 of *Hudson's Theorem on Compact Phase Spaces*:
1. `lemma_7_1_casimir_eigenfunction`: Schur's lemma on the quadratic Casimir operator `C_π̃`
   and strict positivity `λ_π̃ > 0` of its eigenvalue.
2. `theorem_1_4_universal_compact_hudson_a`: existence of an orthogonalizing element
   `g ∈ [G, G]` with `⟨ψ|π(g)|ψ⟩ = 0`.
3. `theorem_1_4_universal_compact_hudson_b`: universal pure-state Wigner negativity on any
   compact connected homogeneous phase space carrying a real-analytic `G`-covariant self-dual
   Stratonovich–Weyl kernel.
-/

open scoped Matrix ComplexConjugate BigOperators
open MeasureTheory

namespace Hudson

/-! ### 1. Schur's Lemma for Commuting Operators on `IsIrreducibleRep` -/

/-- Any complex matrix commuting with an irreducible unitary representation on `ℂ^d` (`d ≥ 1`)
is a scalar multiple of the identity. -/
lemma schur_scalar_of_comm {G : Type*} [Group G] {d : ℕ} (hd : 0 < d)
    {π : UnitaryRep G d} (hirr : IsIrreducibleRep π)
    {C : Matrix (Fin d) (Fin d) ℂ} (hcomm : ∀ g : G, C * π.toFun g = π.toFun g * C) :
    ∃ μ : ℂ, C = μ • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  let fC : Module.End ℂ (EuclideanSpace ℂ (Fin d)) :=
    { toFun := matMulVec C
      map_add' := fun x y ↦ by
        ext r; simp only [matMulVec_apply, PiLp.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        ext r; simp only [matMulVec_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring }
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  haveI : Nontrivial (EuclideanSpace ℂ (Fin d)) := inferInstance
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue fC
  let E : Submodule ℂ (EuclideanSpace ℂ (Fin d)) := fC.eigenspace μ
  have hE_inv : ∀ (g : G) (v : EuclideanSpace ℂ (Fin d)),
      v ∈ E → WithLp.toLp 2 (fun r ↦ ∑ c, π.toFun g r c * v c) ∈ E := by
    intro g v hv
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    change matMulVec C (matMulVec (π.toFun g) v) = μ • matMulVec (π.toFun g) v
    rw [← matMulVec_mul, hcomm g, matMulVec_mul]
    have hv' : matMulVec C v = μ • v := hv
    rw [hv']
    ext r
    simp only [matMulVec_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hE_ne_bot : E ≠ ⊥ := hμ
  have hE_top : E = ⊤ := (hirr E hE_inv).resolve_left hE_ne_bot
  refine ⟨μ, ?_⟩
  ext r c
  let ec : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 (fun i ↦ if i = c then (1 : ℂ) else 0)
  have hec : ec ∈ E := by rw [hE_top]; trivial
  rw [Module.End.mem_eigenspace_iff] at hec
  have hrc := congr_fun (congr_arg (fun v : EuclideanSpace ℂ (Fin d) ↦ (v : Fin d → ℂ)) hec) r
  simpa [fC, matMulVec, ec, Matrix.one_apply, eq_comm] using hrc

/-! ### 2. Lemma 7.1 (Casimir Eigenfunction on the Semisimple Cover) -/

/-- **Lemma 7.1 (Casimir Eigenfunction on the Semisimple Cover)** (Section 7.1, Eq. (7.1)). -/
theorem lemma_7_1_casimir_eigenfunction
    {G Gss : Type*} [Group G] [TopologicalSpace G]
    [Group Gss] [TopologicalSpace Gss] [MeasurableSpace Gss]
    {d : ℕ} (hd : 2 ≤ d) (π : UnitaryRep G d)
    (S : SemisimpleCoverData G Gss d π) :
    ∃ lam : ℝ, 0 < lam ∧
      ∀ (ψ : EuclideanSpace ℂ (Fin d)), ‖ψ‖ = 1 →
        expectVal (π.toFun (S.p 1)) ψ = 1 ∧
        ∀ h : Gss,
          S.lap.laplacian (fun h' ↦ expectVal (π.toFun (S.p h')) ψ) h +
            (lam : ℂ) * expectVal (π.toFun (S.p h)) ψ = 0 := by
  let C : Matrix (Fin d) (Fin d) ℂ := ∑ k : Fin S.dimLie, S.gen k * S.gen k
  have hd_pos : 0 < d := by omega
  obtain ⟨μ, hμ⟩ := schur_scalar_of_comm hd_pos S.piTilde_irred S.casimir_comm
  have hμ_eval : ∀ (ψ : EuclideanSpace ℂ (Fin d)), ‖ψ‖ = 1 →
      μ = -((∑ k : Fin S.dimLie, ‖matMulVec (S.gen k) ψ‖ ^ 2 : ℝ) : ℂ) := by
    intro ψ hψ
    have h1 : expectVal C ψ = μ := by
      dsimp [C]
      rw [hμ, expectVal_smul, expectVal_one_of_norm_one hψ, mul_one]
    have h2 : expectVal C ψ = -((∑ k : Fin S.dimLie, ‖matMulVec (S.gen k) ψ‖ ^ 2 : ℝ) : ℂ) := by
      dsimp [C]
      rw [expectVal_sum]
      push_cast
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsq : S.gen k * S.gen k = -((S.gen k)ᴴ * S.gen k) := by
        rw [S.gen_skewHermitian k, Matrix.neg_mul, neg_neg]
      rw [hsq, ← neg_one_smul ℂ, expectVal_smul, expectVal_conjTranspose_mul_self]
      push_cast; ring
    exact h1.symm.trans h2
  let e0 : EuclideanSpace ℂ (Fin d) :=
    WithLp.toLp 2 (fun i ↦ if i = ⟨0, hd_pos⟩ then (1 : ℂ) else 0)
  have he0_norm : ‖e0‖ = 1 := by
    have hsq : ‖e0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      rw [Finset.sum_eq_single (⟨0, hd_pos⟩ : Fin d)]
      · simp [e0]
      · intro b _ hb; simp [e0, hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    nlinarith [norm_nonneg e0]
  let lam : ℝ := ∑ k : Fin S.dimLie, ‖matMulVec (S.gen k) e0‖ ^ 2
  have hμ_eq : μ = -(lam : ℂ) := hμ_eval e0 he0_norm
  have hlam_nonneg : 0 ≤ lam := Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  have hlam_pos : 0 < lam := by
    refine lt_of_le_of_ne hlam_nonneg ?_
    intro hzero
    have hμ0 : μ = 0 := by rw [hμ_eq, ← hzero]; simp
    have hall_zero : ∀ k : Fin S.dimLie, S.gen k = 0 := by
      intro k
      ext r c
      let ec : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 (fun i ↦ if i = c then (1 : ℂ) else 0)
      have hec_norm : ‖ec‖ = 1 := by
        have hsq : ‖ec‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq]
          rw [Finset.sum_eq_single c]
          · simp [ec]
          · intro b _ hb; simp [ec, hb]
          · intro h; exact absurd (Finset.mem_univ _) h
        nlinarith [norm_nonneg ec]
      have hsum0 : ∑ k' : Fin S.dimLie, ‖matMulVec (S.gen k') ec‖ ^ 2 = 0 := by
        have h := hμ_eval ec hec_norm
        rw [hμ0, eq_comm, neg_eq_zero, Complex.ofReal_eq_zero] at h
        exact h
      have hk0 : ‖matMulVec (S.gen k) ec‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun k' _ ↦ sq_nonneg _)).mp hsum0 k (Finset.mem_univ k)
      have hvec0 : matMulVec (S.gen k) ec = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hk0)
      have hr := congr_fun (congr_arg (fun v : EuclideanSpace ℂ (Fin d) ↦ (v : Fin d → ℂ)) hvec0) r
      simpa [matMulVec, ec] using hr
    obtain ⟨h, hh⟩ := S.piTilde_nontrivial
    exact hh (S.gen_zero_imp_trivial hall_zero h)
  refine ⟨lam, hlam_pos, fun ψ hψ ↦ ⟨?_, ?_⟩⟩
  · rw [map_one, π.map_one', expectVal_one_of_norm_one hψ]
  · intro h
    rw [S.laplacian_matrix_coeff ψ h]
    change expectVal (π.toFun (S.p h) * (∑ k : Fin S.dimLie, S.gen k * S.gen k)) ψ +
      (lam : ℂ) * expectVal (π.toFun (S.p h)) ψ = 0
    rw [hμ, hμ_eq, mul_smul_comm, Matrix.mul_one, expectVal_smul]
    ring

/-! ### 3. Theorem 1.4(a) (Universal Compact-Phase-Space Orthogonality) -/

/-- **Theorem 1.4(a) (Universal Compact-Phase-Space Orthogonality)** (Section 7.2, p. 26). -/
theorem theorem_1_4_universal_compact_hudson_a
    {G Gss : Type*} [Group G] [TopologicalSpace G]
    [Group Gss] [TopologicalSpace Gss] [MeasurableSpace Gss]
    {d : ℕ} (hd : 2 ≤ d) (π : UnitaryRep G d)
    (S : SemisimpleCoverData G Gss d π)
    (ψ : EuclideanSpace ℂ (Fin d)) (hψ : ‖ψ‖ = 1) :
    ∃ g : G, g ∈ commutator G ∧ expectVal (π.toFun g) ψ = 0 := by
  obtain ⟨lam, hlam, hprop⟩ := lemma_7_1_casimir_eigenfunction hd π S
  obtain ⟨h1, heig⟩ := hprop ψ hψ
  let f : Gss → ℂ := fun h ↦ expectVal (π.toFun (S.p h)) ψ
  have hfnz : ∃ h : Gss, f h ≠ 0 := ⟨1, by dsimp [f]; rw [h1]; exact one_ne_zero⟩
  obtain ⟨h0, hh0⟩ :=
    lemma_3_1_zero_locus_riemannian S.lap f lam (S.matrix_coeff_smooth ψ) hfnz hlam heig
  exact ⟨S.p h0, S.p_mem_commutator h0, hh0⟩

/-! ### 4. Theorem 1.4(b) (Universal Compact-Phase-Space Hudson Theorem) -/

/-- Two closed sets covering a nonempty topological space cannot both have empty interior. -/
lemma nonempty_interior_of_union_eq_univ_of_isClosed
    {M : Type*} [TopologicalSpace M] [Nonempty M]
    {A B : Set M} (hA : IsClosed A) (hB : IsClosed B)
    (hcov : A ∪ B = Set.univ) :
    (interior A).Nonempty ∨ (interior B).Nonempty := by
  by_contra h
  push Not at h
  obtain ⟨hA0, hB0⟩ := h
  have hAc_open : IsOpen Aᶜ := hA.isOpen_compl
  by_cases hAc : Aᶜ.Nonempty
  · have hsub : Aᶜ ⊆ B := by
      intro x hx
      have : x ∈ A ∪ B := by rw [hcov]; trivial
      exact this.resolve_left hx
    have hsub_int : Aᶜ ⊆ interior B := interior_maximal hsub hAc_open
    obtain ⟨x, hx⟩ := hAc
    have hxB : x ∈ interior B := hsub_int hx
    rw [hB0] at hxB
    exact hxB
  · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hAc
    have hAuniv : interior A = Set.univ := by rw [hAc, interior_univ]
    obtain ⟨x⟩ := ‹Nonempty M›
    have hxA : x ∈ interior A := by rw [hAuniv]; trivial
    rw [hA0] at hxA
    exact hxA

/-- **Theorem 1.4(b) (Universal Compact-Phase-Space Hudson Theorem)** (Section 7.2, p. 26). -/
theorem theorem_1_4_universal_compact_hudson_b
    {G Gss M : Type*} [Group G] [TopologicalSpace G]
    [Group Gss] [TopologicalSpace Gss] [MeasurableSpace Gss]
    [TopologicalSpace M] [MeasurableSpace M] [MulAction G M]
    {d : ℕ} (hd : 2 ≤ d) (π : UnitaryRep G d)
    (S : SemisimpleCoverData G Gss d π)
    (K : GeneralSWKernel G M d π)
    (ψ : EuclideanSpace ℂ (Fin d)) (hψ : ‖ψ‖ = 1) :
    ∃ x : M, (expectVal (K.Δ x) ψ).re < 0 := by
  haveI := K.compactM
  haveI := K.t2M
  haveI := K.connectedM
  haveI := K.borelM
  haveI := K.mu_openPos
  haveI := K.mu_finite
  obtain ⟨g, _, hg_orth⟩ := theorem_1_4_universal_compact_hudson_a hd π S ψ hψ
  let φ : EuclideanSpace ℂ (Fin d) := matMulVec (π.toFun g) ψ
  have hcov_W : ∀ x : M, expectVal (K.Δ x) φ = expectVal (K.Δ (g⁻¹ • x)) ψ := by
    intro x
    rw [expectVal_matMulVec]
    have hinv : (π.toFun g)ᴴ = π.toFun g⁻¹ := by
      have h1 : π.toFun g * π.toFun g⁻¹ = 1 := by rw [← π.map_mul', mul_inv_cancel, π.map_one']
      calc (π.toFun g)ᴴ = (π.toFun g)ᴴ * (π.toFun g * π.toFun g⁻¹) := by rw [h1, Matrix.mul_one]
        _ = ((π.toFun g)ᴴ * π.toFun g) * π.toFun g⁻¹ := by rw [Matrix.mul_assoc]
        _ = π.toFun g⁻¹ := by rw [(π.unitary' g).2, Matrix.one_mul]
    have hinv' : (π.toFun g⁻¹)ᴴ = π.toFun g := by
      rw [← hinv, Matrix.conjTranspose_conjTranspose]
    rw [hinv, ← hinv', K.covariant g⁻¹ x]
  have htr : ∫ x, expectVal (K.Δ x) ψ * expectVal (K.Δ (g⁻¹ • x)) ψ ∂K.mu = 0 := by
    have h1 := K.tracial (rankOneProj ψ) (rankOneProj φ)
    have h2 : ∀ x : M, (rankOneProj ψ * K.Δ x).trace * (rankOneProj φ * K.Δ x).trace =
        expectVal (K.Δ x) ψ * expectVal (K.Δ (g⁻¹ • x)) ψ := by
      intro x
      rw [trace_rankOneProj_mul, trace_rankOneProj_mul, hcov_W x]
    simp_rw [h2] at h1
    rw [h1, trace_rankOneProj_mul_rankOneProj]
    have hinner : (∑ r : Fin d, star (ψ r) * φ r) = expectVal (π.toFun g) ψ := by
      unfold φ expectVal
      simp only [matMulVec_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
    rw [hinner, hg_orth, zero_mul]
  by_contra hnonneg
  push Not at hnonneg
  have hW_cont : Continuous (fun x : M ↦ expectVal (K.Δ x) ψ) := by
    unfold expectVal
    refine continuous_finset_sum _ fun r _ ↦ continuous_finset_sum _ fun c _ ↦ ?_
    exact (continuous_const.mul (K.continuous_Δ r c)).mul continuous_const
  have hWre_cont : Continuous (fun x : M ↦ (expectVal (K.Δ x) ψ).re) :=
    Complex.continuous_re.comp hW_cont
  have hprod_cont : Continuous (fun x : M ↦
      (expectVal (K.Δ x) ψ).re * (expectVal (K.Δ (g⁻¹ • x)) ψ).re) :=
    hWre_cont.mul (hWre_cont.comp (K.contAction g⁻¹))
  have hprod_re : ∀ x : M,
      expectVal (K.Δ x) ψ * expectVal (K.Δ (g⁻¹ • x)) ψ =
        (((expectVal (K.Δ x) ψ).re * (expectVal (K.Δ (g⁻¹ • x)) ψ).re : ℝ) : ℂ) := by
    intro x
    rw [expectVal_eq_ofReal_re_of_isHermitian (K.hermitian x),
      expectVal_eq_ofReal_re_of_isHermitian (K.hermitian (g⁻¹ • x))]
    push_cast
    rfl
  simp_rw [hprod_re] at htr
  have htr_re : ∫ x, (expectVal (K.Δ x) ψ).re * (expectVal (K.Δ (g⁻¹ • x)) ψ).re ∂K.mu = 0 := by
    have hintC : Integrable (fun x : M ↦
        (((expectVal (K.Δ x) ψ).re * (expectVal (K.Δ (g⁻¹ • x)) ψ).re : ℝ) : ℂ)) K.mu :=
      (Complex.continuous_ofReal.comp hprod_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hre := Complex.reCLM.integral_comp_comm hintC
    simp only [Complex.reCLM_apply, Complex.ofReal_re] at hre
    rw [hre, htr, Complex.zero_re]
  have hprod_nonneg : ∀ x : M,
      0 ≤ (expectVal (K.Δ x) ψ).re * (expectVal (K.Δ (g⁻¹ • x)) ψ).re :=
    fun x ↦ mul_nonneg (hnonneg x) (hnonneg (g⁻¹ • x))
  have hprod_zero := eq_zero_of_integral_eq_zero_of_continuous_nonneg hprod_cont hprod_nonneg htr_re
  let Z : Set M := {x | expectVal (K.Δ x) ψ = 0}
  let gZ : Set M := (fun x : M ↦ g⁻¹ • x) ⁻¹' Z
  have hZ_closed : IsClosed Z := isClosed_eq hW_cont continuous_const
  have hgZ_closed : IsClosed gZ := hZ_closed.preimage (K.contAction g⁻¹)
  have hcov : Z ∪ gZ = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_univ, iff_true, Z, gZ, Set.mem_preimage, Set.mem_setOf_eq]
    rcases mul_eq_zero.mp (hprod_zero x) with h1 | h2
    · left
      rw [expectVal_eq_ofReal_re_of_isHermitian (K.hermitian x), h1, Complex.ofReal_zero]
    · right
      rw [expectVal_eq_ofReal_re_of_isHermitian (K.hermitian (g⁻¹ • x)), h2, Complex.ofReal_zero]
  have hintZ : (interior Z).Nonempty := by
    rcases nonempty_interior_of_union_eq_univ_of_isClosed hZ_closed hgZ_closed hcov with h | h
    · exact h
    · obtain ⟨x, hx⟩ := h
      let hhomeo : M ≃ₜ M :=
        { toFun := fun y ↦ g⁻¹ • y
          invFun := fun y ↦ g • y
          left_inv := fun y ↦ by simp
          right_inv := fun y ↦ by simp
          continuous_toFun := K.contAction g⁻¹
          continuous_invFun := K.contAction g }
      have hx' : g⁻¹ • x ∈ interior Z := by
        have hpre : hhomeo ⁻¹' interior Z = interior (hhomeo ⁻¹' Z) := hhomeo.preimage_interior Z
        have : x ∈ hhomeo ⁻¹' interior Z := by rw [hpre]; exact hx
        exact this
      exact ⟨g⁻¹ • x, hx'⟩
  have hall_zero : ∀ x : M, expectVal (K.Δ x) ψ = 0 :=
    K.analytic_identity ψ (interior Z) isOpen_interior hintZ
      (fun x hx ↦ show x ∈ Z from interior_subset hx)
  have hΔ_int : ∀ r c : Fin d, Integrable (fun x : M ↦ K.Δ x r c) K.mu := fun r c ↦
    (K.continuous_Δ r c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_one : ∫ x, expectVal (K.Δ x) ψ ∂K.mu = 1 := by
    unfold expectVal
    rw [integral_finset_sum _ fun r _ ↦
      integrable_finset_sum _ fun c _ ↦ ((hΔ_int r c).const_mul _).mul_const _]
    have hinner : ∀ r : Fin d,
        ∫ x, ∑ c : Fin d, star (ψ r) * K.Δ x r c * ψ c ∂K.mu =
          ∑ c : Fin d, star (ψ r) * (1 : Matrix (Fin d) (Fin d) ℂ) r c * ψ c := by
      intro r
      rw [integral_finset_sum _ fun c _ ↦ ((hΔ_int r c).const_mul _).mul_const _]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [integral_mul_const, integral_const_mul, K.resolution r c]
    simp_rw [hinner]
    exact expectVal_one_of_norm_one hψ
  have hint_zero : ∫ x, expectVal (K.Δ x) ψ ∂K.mu = 0 := by
    simp [hall_zero]
  rw [hint_zero] at hint_one
  exact zero_ne_one hint_one

end Hudson
