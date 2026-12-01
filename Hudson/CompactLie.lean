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
1. `schur_scalar_of_comm`: Schur's lemma on `IsIrreducibleRep`.
2. `piTilde_irred_of_center_cover` & `piTilde_nontrivial_of_dim_ge_two`: Lemma 7.1(i), derived
   from irreducibility of `π`, `d ≥ 2`, and `G = Z(G) · p(Gss)`.
3. `gen_skewHermitian_of_expMap` & `casimir_comm_of_ad_conj`: skew-Hermiticity of `dπ̃(X_k)`
   from the unitary 1-parameter subgroup derivative, and Casimir commutation from Adjoint
   orthogonality.
4. `lemma_7_1_casimir_eigenfunction`: strict positivity `λ_π̃ > 0` of the Casimir eigenvalue.
5. `theorem_1_4_universal_compact_hudson_a`: existence of `g ∈ [G, G]` with `⟨ψ|π(g)|ψ⟩ = 0`.
6. `analytic_identity_of_charts`: real-analytic identity theorem on a connected manifold `M`
   from the chart atlas in `GeneralSWKernel`.
7. `theorem_1_4_universal_compact_hudson_b`: universal pure-state Wigner negativity on `M`.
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

/-! ### 2. Lemma 7.1(i): Irreducibility and Nontriviality of `π̃ = π ∘ p` -/

/-- Pullback representation `π̃ = π ∘ p` on `Gss`. -/
def piTildeRep {G Gss : Type*} [Group G] [TopologicalSpace G]
    [Group Gss] [TopologicalSpace Gss] [MeasurableSpace Gss]
    {d : ℕ} (π : UnitaryRep G d) (S : SemisimpleCoverData G Gss d π) :
    UnitaryRep Gss d where
  toFun := fun h ↦ π.toFun (S.p h)
  map_one' := by rw [map_one, π.map_one']
  map_mul' := fun a b ↦ by rw [map_mul, π.map_mul']
  unitary' := fun a ↦ π.unitary' (S.p a)

/-- Elements of `Subgroup.center G` act as scalars under an irreducible unitary representation. -/
lemma center_acts_scalar {G : Type*} [Group G] {d : ℕ} (hd : 0 < d)
    {π : UnitaryRep G d} (hirr : IsIrreducibleRep π)
    {z : G} (hz : z ∈ Subgroup.center G) :
    ∃ χ : ℂ, π.toFun z = χ • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  refine schur_scalar_of_comm hd hirr (fun g ↦ ?_)
  rw [← π.map_mul', ← π.map_mul', Subgroup.mem_center_iff.mp hz g]

/-- **Lemma 7.1(i) (Irreducibility)**: Since `G = Z(G) · p(Gss)` and `Z(G)` acts by scalars,
any `π̃`-invariant subspace is `G`-invariant, so `π̃` is irreducible. -/
lemma piTilde_irred_of_center_cover
    {G Gss : Type*} [Group G] [TopologicalSpace G]
    [Group Gss] [TopologicalSpace Gss] [MeasurableSpace Gss]
    {d : ℕ} (hd : 0 < d) (π : UnitaryRep G d) (S : SemisimpleCoverData G Gss d π) :
    IsIrreducibleRep (piTildeRep π S) := by
  intro U hU
  apply S.pi_irred U
  intro g v hv
  obtain ⟨z, h, hz, rfl⟩ := S.decomp_center_cover g
  obtain ⟨χ, hχ⟩ := center_acts_scalar hd S.pi_irred hz
  have hv1 : matMulVec (π.toFun (S.p h)) v ∈ U := hU h v hv
  have hv2 : matMulVec (π.toFun (z * S.p h)) v = χ • matMulVec (π.toFun (S.p h)) v := by
    rw [π.map_mul', matMulVec_mul, hχ]
    ext r
    simp only [matMulVec_apply, PiLp.smul_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  change matMulVec (π.toFun (z * S.p h)) v ∈ U
  rw [hv2]
  exact U.smul_mem χ hv1

/-- **Lemma 7.1(i) (Nontriviality)**: Since `dim ℋ = d ≥ 2` and `π` is irreducible,
`π̃ = π ∘ p` cannot be trivial on `Gss` (otherwise every `π(g)` would be a scalar matrix,
leaving every 1-dimensional subspace invariant). -/
lemma piTilde_nontrivial_of_dim_ge_two
    {G Gss : Type*} [Group G] [TopologicalSpace G]
    [Group Gss] [TopologicalSpace Gss] [MeasurableSpace Gss]
    {d : ℕ} (hd : 2 ≤ d) (π : UnitaryRep G d) (S : SemisimpleCoverData G Gss d π) :
    ∃ h : Gss, π.toFun (S.p h) ≠ 1 := by
  by_contra htriv
  push Not at htriv
  have hd_pos : 0 < d := by omega
  let e0 : EuclideanSpace ℂ (Fin d) :=
    WithLp.toLp 2 (fun i ↦ if i = ⟨0, hd_pos⟩ then (1 : ℂ) else 0)
  let L : Submodule ℂ (EuclideanSpace ℂ (Fin d)) := Submodule.span ℂ ({e0} : Set _)
  have hL_inv : ∀ (g : G) (v : EuclideanSpace ℂ (Fin d)),
      v ∈ L → WithLp.toLp 2 (fun r ↦ ∑ c, π.toFun g r c * v c) ∈ L := by
    intro g v hv
    obtain ⟨z, h, hz, rfl⟩ := S.decomp_center_cover g
    obtain ⟨χ, hχ⟩ := center_acts_scalar hd_pos S.pi_irred hz
    have hpg : π.toFun (z * S.p h) = χ • (1 : Matrix (Fin d) (Fin d) ℂ) := by
      rw [π.map_mul', htriv h, Matrix.mul_one, hχ]
    have hmul : WithLp.toLp 2 (fun r ↦ ∑ c, π.toFun (z * S.p h) r c * v c) = χ • v := by
      ext r
      simp only [hpg, Matrix.smul_apply, Matrix.one_apply, PiLp.smul_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte]
    rw [hmul]
    exact L.smul_mem χ hv
  rcases S.pi_irred L hL_inv with hbot | htop
  · have he0_mem : e0 ∈ L := Submodule.subset_span (Set.mem_singleton e0)
    rw [hbot, Submodule.mem_bot] at he0_mem
    have h0 := congr_arg (fun v : EuclideanSpace ℂ (Fin d) ↦ v ⟨0, hd_pos⟩) he0_mem
    simp [e0] at h0
  · let e1 : EuclideanSpace ℂ (Fin d) :=
      WithLp.toLp 2 (fun i ↦ if i = ⟨1, by omega⟩ then (1 : ℂ) else 0)
    have he1_mem : e1 ∈ L := by rw [htop]; trivial
    rw [Submodule.mem_span_singleton] at he1_mem
    obtain ⟨c, hc⟩ := he1_mem
    have h1 := congr_arg (fun v : EuclideanSpace ℂ (Fin d) ↦ v ⟨1, by omega⟩) hc
    simp [e0, e1] at h1

/-! ### 3. Skew-Hermiticity of `gen k` and Casimir Commutation -/

/-- Differentiating `π̃(exp(t X_k))ᴴ * π̃(exp(t X_k)) = 1` at `t = 0` proves that every
generator `gen k = dπ̃(X_k)` is skew-Hermitian: `(gen k)ᴴ = -gen k`. -/
lemma gen_skewHermitian_of_expMap
    {G Gss : Type*} [Group G] [TopologicalSpace G]
    [Group Gss] [TopologicalSpace Gss] [MeasurableSpace Gss]
    {d : ℕ} (π : UnitaryRep G d) (S : SemisimpleCoverData G Gss d π) (k : Fin S.dimLie) :
    (S.gen k)ᴴ = -S.gen k := by
  let F : ℝ → Matrix (Fin d) (Fin d) ℂ := fun t ↦ π.toFun (S.p (S.expMap k t))
  have hF0 : F 0 = 1 := by
    dsimp [F]; rw [S.expMap_zero k, map_one, π.map_one']
  have hF_entry : ∀ r c : Fin d, HasDerivAt (fun t : ℝ ↦ F t r c) (S.gen k r c) 0 := fun r c ↦
    hasDerivAt_pi.mp (hasDerivAt_pi.mp (S.hasDerivAt_piTilde_expMap k) r) c
  have hF_star : ∀ r c : Fin d,
      HasDerivAt (fun t : ℝ ↦ star (F t r c)) (star (S.gen k r c)) 0 := by
    intro r c
    exact Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 (hF_entry r c)
  ext r c
  have hsum_deriv : HasDerivAt
      (fun t : ℝ ↦ ∑ m : Fin d, star (F t m r) * F t m c)
      (∑ m : Fin d, (star (S.gen k m r) * F 0 m c + star (F 0 m r) * S.gen k m c)) 0 :=
    HasDerivAt.fun_sum fun m _ ↦ (hF_star m r).mul (hF_entry m c)
  have hsum_const : (fun t : ℝ ↦ ∑ m : Fin d, star (F t m r) * F t m c) =
      fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℂ) r c := by
    funext t
    have hu := congr_fun (congr_fun (π.unitary' (S.p (S.expMap k t))).2 r) c
    simpa [F, Matrix.mul_apply, Matrix.conjTranspose_apply] using hu
  rw [hsum_const] at hsum_deriv
  have hzero := hsum_deriv.unique (hasDerivAt_const (0 : ℝ) ((1 : Matrix (Fin d) (Fin d) ℂ) r c))
  rw [hF0] at hzero
  simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    apply_ite star, star_one, star_zero, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hzero
  simp only [Matrix.conjTranspose_apply, Matrix.neg_apply]
  linear_combination hzero

/-- Orthogonality of `Ad(h)` in the Killing-orthonormal basis implies that the quadratic
Casimir operator `C = ∑ k, gen k * gen k` commutes with `π̃(h)` for all `h : Gss`. -/
lemma casimir_comm_of_ad_conj
    {G Gss : Type*} [Group G] [TopologicalSpace G]
    [Group Gss] [TopologicalSpace Gss] [MeasurableSpace Gss]
    {d : ℕ} (π : UnitaryRep G d) (S : SemisimpleCoverData G Gss d π) (h : Gss) :
    (∑ k : Fin S.dimLie, S.gen k * S.gen k) * π.toFun (S.p h) =
    π.toFun (S.p h) * (∑ k : Fin S.dimLie, S.gen k * S.gen k) := by
  let U := π.toFun (S.p h)
  have hUUh : U * Uᴴ = 1 := (π.unitary' (S.p h)).1
  have hUhU : Uᴴ * U = 1 := (π.unitary' (S.p h)).2
  have had_right : S.adMat h * (S.adMat h)ᵀ = 1 := mul_eq_one_comm.mp (S.adMat_orth h)
  have hconjC : U * (∑ k : Fin S.dimLie, S.gen k * S.gen k) * Uᴴ =
      ∑ k : Fin S.dimLie, S.gen k * S.gen k := by
    calc U * (∑ k : Fin S.dimLie, S.gen k * S.gen k) * Uᴴ
        = ∑ k : Fin S.dimLie, U * (S.gen k * S.gen k) * Uᴴ := by
          rw [Finset.mul_sum, Finset.sum_mul]
      _ = ∑ k : Fin S.dimLie, (U * S.gen k * Uᴴ) * (U * S.gen k * Uᴴ) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          calc U * (S.gen k * S.gen k) * Uᴴ
              = U * S.gen k * (Uᴴ * U) * S.gen k * Uᴴ := by
                rw [hUhU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = (U * S.gen k * Uᴴ) * (U * S.gen k * Uᴴ) := by simp only [Matrix.mul_assoc]
      _ = ∑ k : Fin S.dimLie,
            (∑ l₁ : Fin S.dimLie, (S.adMat h l₁ k : ℂ) • S.gen l₁) *
            (∑ l₂ : Fin S.dimLie, (S.adMat h l₂ k : ℂ) • S.gen l₂) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [S.ad_conj h k]
      _ = ∑ l₁ : Fin S.dimLie, ∑ l₂ : Fin S.dimLie,
            ((∑ k : Fin S.dimLie, S.adMat h l₁ k * S.adMat h l₂ k : ℝ) : ℂ) •
              (S.gen l₁ * S.gen l₂) := by
          have hexp : ∀ k : Fin S.dimLie,
              (∑ l₁ : Fin S.dimLie, (S.adMat h l₁ k : ℂ) • S.gen l₁) *
              (∑ l₂ : Fin S.dimLie, (S.adMat h l₂ k : ℂ) • S.gen l₂) =
              ∑ l₁ : Fin S.dimLie, ∑ l₂ : Fin S.dimLie,
                ((S.adMat h l₁ k : ℂ) * (S.adMat h l₂ k : ℂ)) • (S.gen l₁ * S.gen l₂) := by
            intro k
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l₂ _ ↦ ?_
            rw [smul_mul_assoc, mul_smul_comm, smul_smul]
          simp_rw [hexp]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l₂ _ ↦ ?_
          rw [← Finset.sum_smul]
          congr 1
          push_cast
          rfl
      _ = ∑ l₁ : Fin S.dimLie, ∑ l₂ : Fin S.dimLie,
            ((1 : Matrix (Fin S.dimLie) (Fin S.dimLie) ℝ) l₁ l₂ : ℂ) • (S.gen l₁ * S.gen l₂) := by
          refine Finset.sum_congr rfl fun l₁ _ ↦ Finset.sum_congr rfl fun l₂ _ ↦ ?_
          have h1 := congr_fun (congr_fun had_right l₁) l₂
          simp only [Matrix.mul_apply, Matrix.transpose_apply] at h1
          rw [h1]
      _ = ∑ l₁ : Fin S.dimLie, S.gen l₁ * S.gen l₁ := by
          refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
          simp only [Matrix.one_apply, apply_ite ((↑) : ℝ → ℂ), Complex.ofReal_one,
            Complex.ofReal_zero, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
            Finset.mem_univ, ↓reduceIte]
  calc (∑ k : Fin S.dimLie, S.gen k * S.gen k) * U
      = (U * (∑ k : Fin S.dimLie, S.gen k * S.gen k) * Uᴴ) * U := by rw [hconjC]
    _ = U * (∑ k : Fin S.dimLie, S.gen k * S.gen k) * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
    _ = U * (∑ k : Fin S.dimLie, S.gen k * S.gen k) := by rw [hUhU, Matrix.mul_one]

/-! ### 4. Lemma 7.1 (Casimir Eigenfunction on the Semisimple Cover) -/

/-- Helper: differentiating `u ↦ ⟨ψ | A · π̃(exp(u X_k)) · B | ψ⟩` at `u = 0` yields
`⟨ψ | A · dπ̃(X_k) · B | ψ⟩`. -/
private lemma hasDerivAt_expectVal_piTilde_sandwich
    {G Gss : Type*} [Group G] [TopologicalSpace G]
    [Group Gss] [TopologicalSpace Gss] [MeasurableSpace Gss]
    {d : ℕ} (π : UnitaryRep G d) (S : SemisimpleCoverData G Gss d π)
    (A B : Matrix (Fin d) (Fin d) ℂ) (ψ : EuclideanSpace ℂ (Fin d)) (k : Fin S.dimLie) :
    HasDerivAt (fun u : ℝ ↦ expectVal (A * π.toFun (S.p (S.expMap k u)) * B) ψ)
      (expectVal (A * S.gen k * B) ψ) 0 := by
  have hdk : ∀ a b : Fin d,
      HasDerivAt (fun u : ℝ ↦ π.toFun (S.p (S.expMap k u)) a b) (S.gen k a b) 0 :=
    fun a b ↦ hasDerivAt_pi.mp (hasDerivAt_pi.mp (S.hasDerivAt_piTilde_expMap k) a) b
  have hmat : ∀ r c : Fin d,
      HasDerivAt (fun u : ℝ ↦ (A * π.toFun (S.p (S.expMap k u)) * B) r c)
        ((A * S.gen k * B) r c) 0 := by
    intro r c
    have heq : (fun u : ℝ ↦ (A * π.toFun (S.p (S.expMap k u)) * B) r c) =
        fun u : ℝ ↦ ∑ a : Fin d, ∑ b : Fin d, A r a * π.toFun (S.p (S.expMap k u)) a b * B b c := by
      ext u; simp only [Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    have hval : (A * S.gen k * B) r c =
        ∑ a : Fin d, ∑ b : Fin d, A r a * S.gen k a b * B b c := by
      simp only [Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [heq, hval]
    refine HasDerivAt.fun_sum fun a _ ↦ HasDerivAt.fun_sum fun b _ ↦ ?_
    exact ((hdk a b).const_mul (A r a)).mul_const (B b c)
  unfold expectVal
  refine HasDerivAt.fun_sum fun r _ ↦ HasDerivAt.fun_sum fun c _ ↦ ?_
  exact ((hmat r c).const_mul (star (ψ r))).mul_const (ψ c)

/-- **Casimir = Laplace–Beltrami on matrix coefficients** (Lemma 7.1, Section 7.1):
derived from the 1-parameter subgroup law `expMap_add`, `hasDerivAt_piTilde_expMap`, and the
general bi-invariant Laplacian formula `laplacian_eq_sum_secondDeriv`. -/
lemma laplacian_matrix_coeff_of_cover
    {G Gss : Type*} [Group G] [TopologicalSpace G]
    [Group Gss] [TopologicalSpace Gss] [MeasurableSpace Gss]
    {d : ℕ} (π : UnitaryRep G d) (S : SemisimpleCoverData G Gss d π)
    (ψ : EuclideanSpace ℂ (Fin d)) (h : Gss) :
    S.lap.laplacian (fun h' ↦ expectVal (π.toFun (S.p h')) ψ) h =
      expectVal (π.toFun (S.p h) * (∑ k : Fin S.dimLie, S.gen k * S.gen k)) ψ := by
  have h1st : ∀ (k : Fin S.dimLie) (h' : Gss) (t : ℝ),
      deriv (fun s : ℝ ↦ expectVal (π.toFun (S.p (h' * S.expMap k s))) ψ) t =
        expectVal (π.toFun (S.p h') * π.toFun (S.p (S.expMap k t)) * S.gen k) ψ := by
    intro k h' t
    have h0 := hasDerivAt_expectVal_piTilde_sandwich π S
      (π.toFun (S.p h') * π.toFun (S.p (S.expMap k t))) 1 ψ k
    have hshift : HasDerivAt
        (fun s : ℝ ↦ expectVal ((π.toFun (S.p h') * π.toFun (S.p (S.expMap k t))) *
          π.toFun (S.p (S.expMap k (s - t))) * 1) ψ)
        (expectVal ((π.toFun (S.p h') * π.toFun (S.p (S.expMap k t))) * S.gen k * 1) ψ) t := by
      have h0' : HasDerivAt
          (fun u : ℝ ↦ expectVal ((π.toFun (S.p h') * π.toFun (S.p (S.expMap k t))) *
            π.toFun (S.p (S.expMap k u)) * 1) ψ)
          (expectVal ((π.toFun (S.p h') * π.toFun (S.p (S.expMap k t))) * S.gen k * 1) ψ)
          ((fun s : ℝ ↦ s - t) t) := by
        simpa [sub_self] using h0
      have hsub : HasDerivAt (fun s : ℝ ↦ s - t) 1 t := (hasDerivAt_id t).sub_const t
      have hcomp : HasDerivAt
          ((fun u : ℝ ↦ expectVal ((π.toFun (S.p h') * π.toFun (S.p (S.expMap k t))) *
            π.toFun (S.p (S.expMap k u)) * 1) ψ) ∘ (fun s : ℝ ↦ s - t))
          ((1 : ℝ) • expectVal ((π.toFun (S.p h') * π.toFun (S.p (S.expMap k t))) * S.gen k * 1) ψ) t :=
        h0'.scomp t hsub
      simpa [Function.comp_def, one_smul] using hcomp
    have heq : (fun s : ℝ ↦ expectVal ((π.toFun (S.p h') * π.toFun (S.p (S.expMap k t))) *
        π.toFun (S.p (S.expMap k (s - t))) * 1) ψ) =
        fun s : ℝ ↦ expectVal (π.toFun (S.p (h' * S.expMap k s))) ψ := by
      ext s
      rw [Matrix.mul_one, Matrix.mul_assoc, ← π.map_mul', ← map_mul, ← S.expMap_add k t (s - t),
        add_sub_cancel, ← π.map_mul', ← map_mul]
    rw [heq, Matrix.mul_one] at hshift
    exact hshift.deriv
  have h2nd : ∀ (k : Fin S.dimLie) (h' : Gss),
      HasDerivAt (fun t : ℝ ↦ deriv (fun s : ℝ ↦ expectVal (π.toFun (S.p (h' * S.expMap k s))) ψ) t)
        (expectVal (π.toFun (S.p h') * S.gen k * S.gen k) ψ) 0 := by
    intro k h'
    simp_rw [h1st k h']
    exact hasDerivAt_expectVal_piTilde_sandwich π S (π.toFun (S.p h')) (S.gen k) ψ k
  rw [S.laplacian_eq_sum_secondDeriv (S.matrix_coeff_smooth ψ) h2nd h]
  rw [Matrix.mul_sum, expectVal_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_assoc]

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
  have hirr : IsIrreducibleRep (piTildeRep π S) := piTilde_irred_of_center_cover hd_pos π S
  have hcomm : ∀ h : Gss, C * (piTildeRep π S).toFun h = (piTildeRep π S).toFun h * C :=
    fun h ↦ casimir_comm_of_ad_conj π S h
  obtain ⟨μ, hμ⟩ := schur_scalar_of_comm hd_pos hirr hcomm
  have hμ_eval : ∀ (ψ : EuclideanSpace ℂ (Fin d)), ‖ψ‖ = 1 →
      μ = -((∑ k : Fin S.dimLie, ‖matMulVec (S.gen k) ψ‖ ^ 2 : ℝ) : ℂ) := by
    intro ψ hψ
    have h1 : expectVal C ψ = μ := by
      rw [hμ, expectVal_smul, expectVal_one_of_norm_one hψ, mul_one]
    have h2 : expectVal C ψ = -((∑ k : Fin S.dimLie, ‖matMulVec (S.gen k) ψ‖ ^ 2 : ℝ) : ℂ) := by
      dsimp [C]
      rw [expectVal_sum]
      push_cast
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsq : S.gen k * S.gen k = -((S.gen k)ᴴ * S.gen k) := by
        rw [gen_skewHermitian_of_expMap π S k, Matrix.neg_mul, neg_neg]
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
    obtain ⟨h, hh⟩ := piTilde_nontrivial_of_dim_ge_two hd π S
    exact hh (S.gen_zero_imp_trivial hall_zero h)
  refine ⟨lam, hlam_pos, fun ψ hψ ↦ ⟨?_, ?_⟩⟩
  · rw [map_one, π.map_one', expectVal_one_of_norm_one hψ]
  · intro h
    rw [laplacian_matrix_coeff_of_cover π S ψ h]
    change expectVal (π.toFun (S.p h) * C) ψ +
      (lam : ℂ) * expectVal (π.toFun (S.p h)) ψ = 0
    rw [hμ, hμ_eq, mul_smul_comm, Matrix.mul_one, expectVal_smul]
    ring

/-! ### 5. Theorem 1.4(a) (Universal Compact-Phase-Space Orthogonality) -/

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

/-! ### 6. Real-Analytic Identity Theorem from the Chart Atlas & Theorem 1.4(b) -/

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

/-- **Real-Analytic Identity Theorem on `M`**: If `W_ψ(x) = ⟨ψ|Δ(x)|ψ⟩` vanishes on a nonempty
open set `U ⊆ M`, then `W_ψ ≡ 0` on the connected real-analytic manifold `M`. -/
lemma analytic_identity_of_charts
    {G M : Type*} [Group G] [TopologicalSpace M] [MeasurableSpace M] [MulAction G M]
    {d : ℕ} {π : UnitaryRep G d} (K : GeneralSWKernel G M d π)
    (ψ : EuclideanSpace ℂ (Fin d)) (U : Set M)
    (hU_open : IsOpen U) (hU_nonempty : U.Nonempty)
    (hU_zero : ∀ x ∈ U, expectVal (K.Δ x) ψ = 0) :
    ∀ x : M, expectVal (K.Δ x) ψ = 0 := by
  haveI := K.connectedM
  let W : M → ℂ := fun x ↦ expectVal (K.Δ x) ψ
  let S : Set M := interior {p : M | W p = 0}
  have hS_open : IsOpen S := isOpen_interior
  have hU_sub : U ⊆ S := interior_maximal hU_zero hU_open
  have hS_nonempty : S.Nonempty := hU_nonempty.mono hU_sub
  have hS_closed : IsClosed S := by
    rw [← closure_subset_iff_isClosed]
    intro x hx
    let e := K.chart x
    have hx_src : x ∈ e.source := K.mem_chart_source x
    have he_open_src : IsOpen e.source := e.open_source
    have he_open_tgt : IsOpen e.target := e.open_target
    obtain ⟨y0, hy0_src, hy0_S⟩ := mem_closure_iff.mp hx e.source he_open_src hx_src
    let z0 := e y0
    have hz0_tgt : z0 ∈ e.target := e.map_source hy0_src
    have hW_ana : AnalyticOnNhd ℝ (fun z : Fin K.dimM → ℝ ↦ W (e.symm z)) e.target := by
      unfold W expectVal
      have hsum_ana : ∀ (t : Finset (Fin d)) (f : Fin d → (Fin K.dimM → ℝ) → ℂ),
          (∀ i ∈ t, AnalyticOnNhd ℝ (f i) e.target) →
          AnalyticOnNhd ℝ (fun z ↦ ∑ i ∈ t, f i z) e.target := by
        intro t f hf
        induction t using Finset.induction_on with
        | empty => simpa using analyticOnNhd_const (𝕜 := ℝ) (v := (0 : ℂ)) (s := e.target)
        | insert a t ha ih =>
          have h1 : (fun z ↦ ∑ i ∈ insert a t, f i z) = fun z ↦ f a z + ∑ i ∈ t, f i z := by
            funext z; exact Finset.sum_insert ha
          rw [h1]
          exact (hf a (Finset.mem_insert_self a t)).add
            (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      refine hsum_ana Finset.univ _ fun r _ ↦ hsum_ana Finset.univ _ fun c _ ↦ ?_
      exact (analyticOnNhd_const.mul (K.Δ_analytic_in_chart x r c)).mul analyticOnNhd_const
    let V : Set (Fin K.dimM → ℝ) := e.target ∩ e.symm ⁻¹' (e.source ∩ S)
    have hV_open : IsOpen V :=
      e.continuousOn_symm.isOpen_inter_preimage he_open_tgt (he_open_src.inter isOpen_interior)
    have hz0_V : z0 ∈ V :=
      ⟨hz0_tgt, by rw [Set.mem_preimage, e.left_inv hy0_src]; exact ⟨hy0_src, hy0_S⟩⟩
    have hev : (fun z : Fin K.dimM → ℝ ↦ W (e.symm z)) =ᶠ[nhds z0] 0 := by
      refine Filter.eventuallyEq_of_mem (hV_open.mem_nhds hz0_V) fun z hz ↦ ?_
      have hmem : e.symm z ∈ S := hz.2.2
      exact interior_subset (s := {p | W p = 0}) hmem
    have hEqOn := hW_ana.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (K.chart_target_preconnected x) hz0_tgt hev
    have hsrc_sub : e.source ⊆ S := by
      refine interior_maximal (fun p hp ↦ ?_) he_open_src
      have h0 : W (e.symm (e p)) = 0 := hEqOn (e.map_source hp)
      rw [e.left_inv hp] at h0
      exact h0
    exact hsrc_sub hx_src
  have hS_univ : S = Set.univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ hS_nonempty
  intro x
  have hxS : x ∈ S := by rw [hS_univ]; trivial
  exact interior_subset (s := {p | W p = 0}) hxS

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
    analytic_identity_of_charts K ψ (interior Z) isOpen_interior hintZ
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
