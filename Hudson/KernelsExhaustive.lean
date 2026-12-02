/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import ChallengeDefs
import Hudson.Basic
import Hudson.KernelsPoly
import Hudson.KernelsTensors
import Hudson.KernelsSWProof
import Hudson.KernelsProp22

/-!
# Exhaustiveness of the `2^{2j}` Stratonovich–Weyl Kernels on `S²` (Remark, p. 7)

This module proves the converse Remark on p. 7 of *Hudson's Theorem on Compact Phase Spaces*:
every `SU(2)`-covariant self-dual Stratonovich–Weyl kernel `Δ : S² → ℒ_sa(ℋ_j)` satisfying
`IsSphericalSWKernel twoJ Δ` coincides with `generalSWKernel twoJ ε` for a unique sign vector
`ε : SignVector twoJ`.
-/

open scoped Matrix ComplexConjugate BigOperators Polynomial Matrix.Norms.L2Operator

namespace Hudson

private lemma rodriguesS2_ez_ez (θ : ℝ) : rodriguesS2 ezS2 θ ezS2 = ezS2 := by
  apply Subtype.ext; ext i; fin_cases i <;>
    simp [rodriguesS2, rodriguesVec, cross3, dot3, ezS2, mkVec3]

private lemma spinDotJ_ez (twoJ : ℕ) : spinDotJ twoJ ezS2.1 = spinJz twoJ := by
  ext r c
  simp [spinDotJ, ezS2, mkVec3]

private lemma comm_spinJz_of_covariant {twoJ : ℕ} {Δ : Sphere2 → SpinOp twoJ}
    (hcov : ∀ (a : Sphere2) (θ : ℝ) (n : Sphere2),
      spinRot twoJ a.1 θ * Δ n * (spinRot twoJ a.1 θ)ᴴ = Δ (rodriguesS2 a θ n)) :
    spinJz twoJ * Δ ezS2 = Δ ezS2 * spinJz twoJ := by
  have hcomm_rot : ∀ θ : ℝ, spinRot twoJ ezS2.1 θ * Δ ezS2 - Δ ezS2 * spinRot twoJ ezS2.1 θ = 0 := by
    intro θ
    have h1 := hcov ezS2 θ ezS2
    rw [rodriguesS2_ez_ez] at h1
    have h2 : spinRot twoJ ezS2.1 θ * Δ ezS2 = Δ ezS2 * spinRot twoJ ezS2.1 θ := by
      calc spinRot twoJ ezS2.1 θ * Δ ezS2
          = (spinRot twoJ ezS2.1 θ * Δ ezS2 * (spinRot twoJ ezS2.1 θ)ᴴ) *
              spinRot twoJ ezS2.1 θ := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, spinRot_conjTranspose_mul, Matrix.mul_one]
        _ = Δ ezS2 * spinRot twoJ ezS2.1 θ := by rw [h1]
    rw [h2, sub_self]
  have hd : HasDerivAt (fun θ : ℝ ↦ spinRot twoJ ezS2.1 θ * Δ ezS2 - Δ ezS2 * spinRot twoJ ezS2.1 θ)
      ((-Complex.I • spinDotJ twoJ ezS2.1) * Δ ezS2 -
        Δ ezS2 * (-Complex.I • spinDotJ twoJ ezS2.1)) 0 :=
    ((hasDerivAt_spinRot_zero twoJ ezS2).mul_const (Δ ezS2)).sub
      ((hasDerivAt_spinRot_zero twoJ ezS2).const_mul (Δ ezS2))
  have hzero : (fun θ : ℝ ↦ spinRot twoJ ezS2.1 θ * Δ ezS2 - Δ ezS2 * spinRot twoJ ezS2.1 θ) =
      fun _ ↦ 0 := funext hcomm_rot
  rw [hzero] at hd
  have heq := hd.unique (hasDerivAt_const (0 : ℝ) (0 : SpinOp twoJ))
  rw [spinDotJ_ez] at heq
  have hfac : (-Complex.I) • (spinJz twoJ * Δ ezS2 - Δ ezS2 * spinJz twoJ) = 0 := by
    simpa [Matrix.smul_mul, Matrix.mul_smul, smul_sub] using heq
  have hI : (-Complex.I : ℂ) ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
  have hsub : spinJz twoJ * Δ ezS2 - Δ ezS2 * spinJz twoJ = 0 :=
    (smul_eq_zero.mp hfac).resolve_left hI
  exact sub_eq_zero.mp hsub

private lemma diagonal_of_comm_spinJz {twoJ : ℕ} {A : SpinOp twoJ}
    (hcomm : spinJz twoJ * A = A * spinJz twoJ) :
    ∀ r c : Fin (twoJ + 1), r ≠ c → A r c = 0 := by
  intro r c hne
  have hrc := congr_fun (congr_fun hcomm r) c
  simp only [spinJz, Matrix.diagonal_mul, Matrix.mul_diagonal] at hrc
  have hsub : ((spinM twoJ r : ℂ) - (spinM twoJ c : ℂ)) * A r c = 0 := by
    linear_combination hrc
  have hmne : (spinM twoJ r : ℂ) - (spinM twoJ c : ℂ) ≠ 0 := by
    intro h0
    have h1 : spinM twoJ r = spinM twoJ c := by exact_mod_cast sub_eq_zero.mp h0
    unfold spinM at h1
    have h2 : (r : ℝ) = (c : ℝ) := by linarith
    have h3 : r.val = c.val := by exact_mod_cast h2
    exact hne (Fin.ext h3)
  exact (mul_eq_zero.mp hsub).resolve_left hmne

private lemma sphereMuIntegralC_const (twoJ : ℕ) (z : ℂ) :
    sphereMuIntegralC twoJ (fun _ ↦ z) = ((twoJ : ℂ) + 1) * z := by
  unfold sphereMuIntegralC
  simp only [intervalIntegral.integral_const, Complex.real_smul, sub_zero, sub_neg_eq_add]
  push_cast
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]
  ring

private lemma sphereMuIntegralC_sum {twoJ : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → Sphere2 → ℂ) (hF : ∀ i ∈ s, Continuous (F i)) :
    sphereMuIntegralC twoJ (fun n ↦ ∑ i ∈ s, F i n) =
      ∑ i ∈ s, sphereMuIntegralC twoJ (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sphereMuIntegralC]
  | insert a s ha ih =>
    have hFa : Continuous (F a) := hF a (Finset.mem_insert_self a s)
    have hFs : ∀ i ∈ s, Continuous (F i) := fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    have hsum_cont : Continuous (fun n ↦ ∑ i ∈ s, F i n) :=
      continuous_finset_sum s fun i hi ↦ hFs i hi
    simp only [Finset.sum_insert ha]
    rw [← ih hFs]
    unfold sphereMuIntegralC
    have hinner : ∀ u : ℝ,
        ∫ φ in (0 : ℝ)..(2 * Real.pi), (F a (spherePtS2 u φ) + ∑ i ∈ s, F i (spherePtS2 u φ)) =
          (∫ φ in (0 : ℝ)..(2 * Real.pi), F a (spherePtS2 u φ)) +
          (∫ φ in (0 : ℝ)..(2 * Real.pi), ∑ i ∈ s, F i (spherePtS2 u φ)) := by
      intro u
      exact intervalIntegral.integral_add
        ((hFa.comp (continuous_spherePtS2.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _)
        ((hsum_cont.comp (continuous_spherePtS2.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _)
    simp_rw [hinner]
    have houter_a : Continuous (fun u : ℝ ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi), F a (spherePtS2 u φ)) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ))
        (f := fun u φ ↦ F a (spherePtS2 u φ)) (hFa.comp continuous_spherePtS2) (0 : ℝ) (2 * Real.pi)
    have houter_s : Continuous (fun u : ℝ ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi), ∑ i ∈ s, F i (spherePtS2 u φ)) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ))
        (f := fun u φ ↦ ∑ i ∈ s, F i (spherePtS2 u φ)) (hsum_cont.comp continuous_spherePtS2)
        (0 : ℝ) (2 * Real.pi)
    rw [intervalIntegral.integral_add (houter_a.intervalIntegrable _ _) (houter_s.intervalIntegrable _ _)]
    ring

/-- **Exhaustiveness of the `2^{2j}` Stratonovich–Weyl Kernels on `S²` (Minimal Hypotheses)**
(Remark, p. 7): Every continuous `SU(2)`-covariant Hermitian map `Δ : S² → ℒ_sa(ℋ_j)` with
unit trace and traciality equals `generalSWKernel twoJ ε` for a unique `ε : SignVector twoJ`. -/
theorem spherical_sw_kernel_exhaustive_of_minimal (twoJ : ℕ) (Δ : Sphere2 → SpinOp twoJ)
    (hcont : Continuous Δ)
    (hherm : ∀ n : Sphere2, (Δ n).IsHermitian)
    (htrace : ∀ n : Sphere2, (Δ n).trace = 1)
    (hcov : ∀ (a : Sphere2) (θ : ℝ) (n : Sphere2),
      spinRot twoJ a.1 θ * Δ n * (spinRot twoJ a.1 θ)ᴴ = Δ (rodriguesS2 a θ n))
    (htracial : ∀ A B : SpinOp twoJ,
      sphereMuIntegralC twoJ (fun n ↦ wignerFn Δ A n * wignerFn Δ B n) = (A * B).trace) :
    ∃! ε : SignVector twoJ, Δ = generalSWKernel twoJ ε := by
  -- Step 1: `Δ ezS2` is diagonal and Hermitian, hence has real diagonal entries `d k`.
  have hcomm := comm_spinJz_of_covariant hcov
  have hdiag := diagonal_of_comm_spinJz hcomm
  let d : Fin (twoJ + 1) → ℝ := fun k ↦ (Δ ezS2 k k).re
  have hd_eq : ∀ k : Fin (twoJ + 1), Δ ezS2 k k = (d k : ℂ) := by
    intro k
    have hh := congr_fun (congr_fun (hherm ezS2) k) k
    simp only [Matrix.conjTranspose_apply, Complex.star_def] at hh
    apply Complex.ext
    · rfl
    · have him := congr_arg Complex.im hh
      simp only [Complex.conj_im] at him
      simp only [Complex.ofReal_im]
      linarith
  -- Step 2: Expand `d` in the discrete orthonormal polynomial basis `discPoly twoJ`.
  let c : Fin (twoJ + 1) → ℝ := fun l ↦
    ∑ k : Fin (twoJ + 1), Polynomial.eval (spinM twoJ k) (discPoly twoJ l) * d k
  have hd_expand : ∀ k : Fin (twoJ + 1),
      d k = ∑ l : Fin (twoJ + 1), c l * Polynomial.eval (spinM twoJ k) (discPoly twoJ l) := by
    have hinj : Set.InjOn (spinM twoJ) (Finset.univ : Finset (Fin (twoJ + 1))) := by
      intro i _ j _ hij
      unfold spinM at hij
      have h1 : (i : ℝ) = (j : ℝ) := by linarith
      exact Fin.ext (by exact_mod_cast h1)
    let p : ℝ[X] := Lagrange.interpolate Finset.univ (spinM twoJ) d
    have hp_deg : p.natDegree ≤ twoJ := by
      have hlt : p.degree < (Finset.univ : Finset (Fin (twoJ + 1))).card :=
        Lagrange.degree_interpolate_lt d hinj
      rw [Finset.card_univ, Fintype.card_fin] at hlt
      by_cases hp0 : p = 0
      · simp [hp0]
      · rw [Polynomial.degree_eq_natDegree hp0] at hlt
        have hlt' : p.natDegree < twoJ + 1 := by exact_mod_cast hlt
        omega
    have hp_eval : ∀ k : Fin (twoJ + 1), Polynomial.eval (spinM twoJ k) p = d k := fun k ↦
      Lagrange.eval_interpolate_at_node d hinj (Finset.mem_univ k)
    have ha := discPoly_span_of_deg_le (twoJ := twoJ) le_rfl p hp_deg
    have hac : ∀ l : Fin (twoJ + 1), discIP twoJ p (discPoly twoJ l) = c l := by
      intro l
      unfold discIP; dsimp [c]
      refine Finset.sum_congr rfl fun k' _ ↦ ?_
      rw [hp_eval k', mul_comm]
    intro k
    rw [← hp_eval k, ha]
    simp only [Polynomial.eval_finset_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [if_pos (Nat.le_of_lt_succ l.isLt), Polynomial.eval_mul, Polynomial.eval_C, hac l]
  have hΔ_ez : Δ ezS2 = ∑ l : Fin (twoJ + 1),
      (c l : ℂ) • evalRealPolyOp (discPoly twoJ l) (spinJz twoJ) := by
    ext r c'
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hrc : r = c'
    · subst hrc
      rw [hd_eq r, hd_expand r]
      push_cast
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hev := evalRealPolyOp_diagonal (discPoly twoJ l) (spinM twoJ)
      rw [show spinJz twoJ = Matrix.diagonal (fun k ↦ (spinM twoJ k : ℂ)) from rfl, hev]
      simp
    · rw [hdiag r c' hrc]
      symm
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      have hev := evalRealPolyOp_diagonal (discPoly twoJ l) (spinM twoJ)
      rw [show spinJz twoJ = Matrix.diagonal (fun k ↦ (spinM twoJ k : ℂ)) from rfl, hev]
      simp [hrc]
  -- Step 3: Extend to all `n ∈ S²` by `SO(3)`-covariance.
  have hΔ_eq : ∀ n : Sphere2, Δ n = ∑ l : Fin (twoJ + 1),
      (c l : ℂ) • evalRealPolyOp (discPoly twoJ l) (spinDotJ twoJ n.1) := by
    intro n
    obtain ⟨a, θ, haθ⟩ := exists_rodrigues_ez_eq n
    have hro : rodriguesS2 a θ ezS2 = n := Subtype.ext haθ
    rw [← hro, ← hcov a θ ezS2, hΔ_ez]
    simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    congr 1
    rw [evalRealPolyOp_conj (discPoly twoJ l) (spinRot twoJ a.1 θ) (spinJz twoJ)
      (spinRot_mul_conjTranspose twoJ a.1 θ) (spinRot_conjTranspose_mul twoJ a.1 θ),
      ← spinDotJ_ez, spinRot_conj_spinDotJ]
    rfl
  -- Step 4: Use traciality on each irreducible tensor sector `l` to get `(c l)² = (2l+1)/(2j+1)`.
  have hc_sq : ∀ l : Fin (twoJ + 1), (c l) ^ 2 = (2 * (l.val : ℝ) + 1) / ((twoJ : ℝ) + 1) := by
    intro l
    let Pl : SpinOp twoJ → SpinOp twoJ := fun X ↦
      ∑ k : Fin (2 * l.val + 1), ((tensorONB twoJ ⟨l, k⟩)ᴴ * X).trace • tensorONB twoJ ⟨l, k⟩
    -- `Pl` commutes with `SO(3)`-conjugation.
    have hPl_conj : ∀ (a : Sphere2) (θ : ℝ) (X : SpinOp twoJ),
        spinRot twoJ a.1 θ * Pl X * (spinRot twoJ a.1 θ)ᴴ =
          Pl (spinRot twoJ a.1 θ * X * (spinRot twoJ a.1 θ)ᴴ) := by
      intro a θ X
      let U := spinRot twoJ a.1 θ
      have hU1 : U * Uᴴ = 1 := spinRot_mul_conjTranspose twoJ a.1 θ
      have hU2 : Uᴴ * U = 1 := spinRot_conjTranspose_mul twoJ a.1 θ
      have hPl_in : ∀ Y : SpinOp twoJ,
          adCasimir Y = ((l.val * (l.val + 1) : ℕ) : ℂ) • Y → Pl Y = Y := by
        intro Y hY
        conv_rhs => rw [tensorONB_expand twoJ Y]
        dsimp [Pl]
        rw [Fintype.sum_sigma]
        rw [Finset.sum_eq_single l]
        · intro l' _ hl'
          refine Finset.sum_eq_zero fun k' _ ↦ ?_
          have h1 : (((l.val * (l.val + 1) : ℕ) : ℂ) - ((l'.val * (l'.val + 1) : ℕ) : ℂ)) *
              ((tensorONB twoJ ⟨l', k'⟩)ᴴ * Y).trace = 0 := by
            have hA := trace_conjTranspose_adCasimir (tensorONB twoJ ⟨l', k'⟩) Y
            have hl'_eig : adCasimir (tensorONB twoJ ⟨l', k'⟩) =
                ((l'.val * (l'.val + 1) : ℕ) : ℂ) • tensorONB twoJ ⟨l', k'⟩ := by
              unfold tensorONB
              dsimp only
              rw [adCasimir_smul, adCasimir_tensorRaw, smul_comm]; push_cast; rfl
            rw [hY, hl'_eig, Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul,
              Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul] at hA
            have hstar : star (((l'.val * (l'.val + 1) : ℕ) : ℂ)) = ((l'.val * (l'.val + 1) : ℕ) : ℂ) := by
              simp
            rw [hstar] at hA
            linear_combination -hA
          have hne_eig : (((l.val * (l.val + 1) : ℕ) : ℂ) - ((l'.val * (l'.val + 1) : ℕ) : ℂ)) ≠ 0 := by
            intro h0
            have hR : (l.val : ℝ) * ((l.val : ℝ) + 1) = (l'.val : ℝ) * ((l'.val : ℝ) + 1) := by
              have hC : ((l.val * (l.val + 1) : ℕ) : ℂ) = ((l'.val * (l'.val + 1) : ℕ) : ℂ) :=
                sub_eq_zero.mp h0
              exact_mod_cast hC
            have hdiff : ((l.val : ℝ) - (l'.val : ℝ)) * ((l.val : ℝ) + (l'.val : ℝ) + 1) = 0 := by
              linarith
            have hpos : (0 : ℝ) < (l.val : ℝ) + (l'.val : ℝ) + 1 := by positivity
            have heq : (l.val : ℝ) = (l'.val : ℝ) := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hpos.ne')
            exact hl' (Fin.ext (by exact_mod_cast heq)).symm
          have htr0 := (mul_eq_zero.mp h1).resolve_left hne_eig
          rw [htr0, zero_smul]
        · intro h; exact absurd (Finset.mem_univ l) h
      have hPl_eig : adCasimir (Pl X) = ((l.val * (l.val + 1) : ℕ) : ℂ) • Pl X := by
        dsimp [Pl]
        have hsum : ∀ s : Finset (Fin (2 * l.val + 1)),
            adCasimir (∑ k ∈ s, ((tensorONB twoJ ⟨l, k⟩)ᴴ * X).trace • tensorONB twoJ ⟨l, k⟩) =
              ((l.val * (l.val + 1) : ℕ) : ℂ) •
                ∑ k ∈ s, ((tensorONB twoJ ⟨l, k⟩)ᴴ * X).trace • tensorONB twoJ ⟨l, k⟩ := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp [adCasimir_zero]
          | insert k s hk ih =>
            rw [Finset.sum_insert hk, adCasimir_add, adCasimir_smul, ih, smul_add]
            congr 1
            have h1 : adCasimir (tensorONB twoJ ⟨l, k⟩) =
                ((l.val * (l.val + 1) : ℕ) : ℂ) • tensorONB twoJ ⟨l, k⟩ := by
              unfold tensorONB; dsimp only; rw [adCasimir_smul, adCasimir_tensorRaw, smul_comm]; push_cast; rfl
            rw [h1, smul_comm]
        exact hsum Finset.univ
      have hUPl : Pl (U * Pl X * Uᴴ) = U * Pl X * Uᴴ := by
        apply hPl_in
        change adCasimir (spinRot twoJ a.1 θ * Pl X * (spinRot twoJ a.1 θ)ᴴ) = _
        rw [adCasimir_conj a θ (Pl X), hPl_eig, Matrix.mul_smul, Matrix.smul_mul]
      have hUrem : Pl (U * (X - Pl X) * Uᴴ) = 0 := by
        dsimp [Pl]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have htr0 : ((tensorONB twoJ ⟨l, k⟩)ᴴ * (U * (X - Pl X) * Uᴴ)).trace = 0 := by
          have hrot : ((tensorONB twoJ ⟨l, k⟩)ᴴ * (U * (X - Pl X) * Uᴴ)).trace =
              ((Uᴴ * tensorONB twoJ ⟨l, k⟩ * U)ᴴ * (X - Pl X)).trace := by
            have h1 : (Uᴴ * tensorONB twoJ ⟨l, k⟩ * U)ᴴ = Uᴴ * (tensorONB twoJ ⟨l, k⟩)ᴴ * U := by
              simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
            rw [h1]
            calc ((tensorONB twoJ ⟨l, k⟩)ᴴ * (U * (X - Pl X) * Uᴴ)).trace
                = (((tensorONB twoJ ⟨l, k⟩)ᴴ * (U * (X - Pl X))) * Uᴴ).trace := by
                  simp [Matrix.mul_assoc]
              _ = (Uᴴ * ((tensorONB twoJ ⟨l, k⟩)ᴴ * (U * (X - Pl X)))).trace := by
                  rw [Matrix.trace_mul_comm]
              _ = (Uᴴ * (tensorONB twoJ ⟨l, k⟩)ᴴ * U * (X - Pl X)).trace := by
                  simp [Matrix.mul_assoc]
          rw [hrot]
          have hY_eig : adCasimir (Uᴴ * tensorONB twoJ ⟨l, k⟩ * U) =
              ((l.val * (l.val + 1) : ℕ) : ℂ) • (Uᴴ * tensorONB twoJ ⟨l, k⟩ * U) := by
            have hU_neg : Uᴴ = spinRot twoJ a.1 (-θ) := spinRot_conjTranspose twoJ a.1 θ
            have hU_neg' : U = (spinRot twoJ a.1 (-θ))ᴴ := by rw [spinRot_conjTranspose, neg_neg]
            rw [hU_neg, hU_neg', adCasimir_conj a (-θ)]
            have hl_eig : adCasimir (tensorONB twoJ ⟨l, k⟩) =
                ((l.val * (l.val + 1) : ℕ) : ℂ) • tensorONB twoJ ⟨l, k⟩ := by
              unfold tensorONB; dsimp only; rw [adCasimir_smul, adCasimir_tensorRaw, smul_comm]; push_cast; rfl
            rw [hl_eig, Matrix.mul_smul, Matrix.smul_mul]
          have hY_eq := hPl_in _ hY_eig
          rw [← hY_eq]
          dsimp [Pl]
          simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Finset.sum_mul,
            Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
          refine Finset.sum_eq_zero fun k' _ ↦ ?_
          have horth : ((tensorONB twoJ ⟨l, k'⟩)ᴴ * (X - Pl X)).trace = 0 := by
            rw [Matrix.mul_sub, Matrix.trace_sub]
            dsimp [Pl]
            simp only [Finset.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
              smul_eq_mul]
            rw [Finset.sum_eq_single k']
            · rw [tensorONB_orthonormal, if_pos rfl, mul_one, sub_self]
            · intro k'' _ hk''
              have hne : (⟨l, k'⟩ : TensorIdx twoJ) ≠ ⟨l, k''⟩ := by intro h; exact hk'' (by cases h; rfl)
              rw [tensorONB_orthonormal, if_neg hne, mul_zero]
            · intro h; exact absurd (Finset.mem_univ k') h
          rw [horth, mul_zero]
        rw [htr0, zero_smul]
      have hdecomp : U * X * Uᴴ = U * Pl X * Uᴴ + U * (X - Pl X) * Uᴴ := by
        rw [Matrix.mul_sub, Matrix.sub_mul, add_sub_cancel]
      rw [hdecomp]
      have hPl_add : ∀ A B : SpinOp twoJ, Pl (A + B) = Pl A + Pl B := by
        intro A B; dsimp [Pl]; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by
          rw [Matrix.mul_add, Matrix.trace_add, add_smul]
      rw [hPl_add, hUPl, hUrem, add_zero]
    -- Compute `((Pl (Δ ezS2))ᴴ * Pl (Δ ezS2)).trace = (c l)²`.
    have hPl_ez : Pl (Δ ezS2) = (c l : ℂ) • evalRealPolyOp (discPoly twoJ l) (spinJz twoJ) := by
      let kl : Fin (2 * l.val + 1) := ⟨l.val, by omega⟩
      have hkl_onb : tensorONB twoJ ⟨l, kl⟩ = evalRealPolyOp (discPoly twoJ l) (spinJz twoJ) := by
        have hraw : tensorRaw twoJ l kl = evalRealPolyOp (discPoly twoJ l) (spinJz twoJ) := by
          unfold tensorRaw; simp [kl]
        have hnorm1 : ((evalRealPolyOp (discPoly twoJ l) (spinJz twoJ))ᴴ *
            evalRealPolyOp (discPoly twoJ l) (spinJz twoJ)).trace = 1 := by
          rw [(evalRealPolyOp_isHermitian (discPoly twoJ l) (spinJz_isHermitian twoJ)).eq]
          rw [show spinJz twoJ = Matrix.diagonal (fun k ↦ (spinM twoJ k : ℂ)) from rfl,
            evalRealPolyOp_diagonal, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
          have h := discPoly_orthonormal twoJ l l
          simp only [↓reduceIte] at h
          exact_mod_cast h
        unfold tensorONB
        dsimp only
        rw [hraw, hnorm1, Complex.one_re, Real.sqrt_one, div_one, Complex.ofReal_one, one_smul]
      have hQ_onb : ∀ l' : Fin (twoJ + 1),
          evalRealPolyOp (discPoly twoJ l') (spinJz twoJ) =
            tensorONB twoJ ⟨l', ⟨l'.val, by omega⟩⟩ := by
        intro l'
        have hraw : tensorRaw twoJ l' ⟨l'.val, by omega⟩ =
            evalRealPolyOp (discPoly twoJ l') (spinJz twoJ) := by
          unfold tensorRaw; simp
        have hnorm1 : ((evalRealPolyOp (discPoly twoJ l') (spinJz twoJ))ᴴ *
            evalRealPolyOp (discPoly twoJ l') (spinJz twoJ)).trace = 1 := by
          rw [(evalRealPolyOp_isHermitian (discPoly twoJ l') (spinJz_isHermitian twoJ)).eq]
          rw [show spinJz twoJ = Matrix.diagonal (fun k ↦ (spinM twoJ k : ℂ)) from rfl,
            evalRealPolyOp_diagonal, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
          have h := discPoly_orthonormal twoJ l' l'
          simp only [↓reduceIte] at h
          exact_mod_cast h
        unfold tensorONB
        dsimp only
        rw [hraw, hnorm1, Complex.one_re, Real.sqrt_one, div_one, Complex.ofReal_one, one_smul]
      dsimp [Pl]
      rw [Finset.sum_eq_single kl]
      · rw [hΔ_ez]
        simp only [Finset.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
        rw [Finset.sum_eq_single l]
        · rw [hQ_onb l, tensorONB_orthonormal, if_pos rfl, mul_one, hkl_onb]
          ext i j; simp [Matrix.smul_apply, Complex.real_smul]
        · intro l' _ hl'
          rw [hQ_onb l', tensorONB_orthonormal, if_neg (by intro h; exact hl' (by cases h; rfl)),
            mul_zero]
        · intro h; exact absurd (Finset.mem_univ l) h
      · intro k _ hk
        rw [hΔ_ez]
        simp only [Finset.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
        have htr0 : ∑ l' : Fin (twoJ + 1),
            (c l' : ℂ) * ((tensorONB twoJ ⟨l, k⟩)ᴴ * evalRealPolyOp (discPoly twoJ l') (spinJz twoJ)).trace = 0 := by
          refine Finset.sum_eq_zero fun l' _ ↦ ?_
          rw [hQ_onb l', tensorONB_orthonormal, if_neg]
          · ring
          · intro h
            cases h
            exact hk rfl
        rw [htr0, zero_smul]
      · intro h; exact absurd (Finset.mem_univ kl) h
    have hPl_norm_const : ∀ n : Sphere2,
        ((Pl (Δ n))ᴴ * Pl (Δ n)).trace = (c l : ℂ) ^ 2 := by
      intro n
      obtain ⟨a, θ, haθ⟩ := exists_rodrigues_ez_eq n
      have hro : rodriguesS2 a θ ezS2 = n := Subtype.ext haθ
      rw [← hro, ← hcov a θ ezS2, ← hPl_conj a θ (Δ ezS2)]
      let U := spinRot twoJ a.1 θ
      have hU1 : U * Uᴴ = 1 := spinRot_mul_conjTranspose twoJ a.1 θ
      have hU2 : Uᴴ * U = 1 := spinRot_conjTranspose_mul twoJ a.1 θ
      have hinv : ((U * Pl (Δ ezS2) * Uᴴ)ᴴ * (U * Pl (Δ ezS2) * Uᴴ)).trace =
          ((Pl (Δ ezS2))ᴴ * Pl (Δ ezS2)).trace := by
        have h1 : (U * Pl (Δ ezS2) * Uᴴ)ᴴ = U * (Pl (Δ ezS2))ᴴ * Uᴴ := by
          simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        rw [h1]
        calc (U * (Pl (Δ ezS2))ᴴ * Uᴴ * (U * Pl (Δ ezS2) * Uᴴ)).trace
            = (U * ((Pl (Δ ezS2))ᴴ * (Uᴴ * U) * Pl (Δ ezS2)) * Uᴴ).trace := by
              simp [Matrix.mul_assoc]
          _ = (U * ((Pl (Δ ezS2))ᴴ * Pl (Δ ezS2)) * Uᴴ).trace := by rw [hU2, Matrix.mul_one]
          _ = (Uᴴ * (U * ((Pl (Δ ezS2))ᴴ * Pl (Δ ezS2)))).trace := by
              rw [Matrix.trace_mul_comm]
          _ = ((Pl (Δ ezS2))ᴴ * Pl (Δ ezS2)).trace := by
              rw [← Matrix.mul_assoc, hU2, Matrix.one_mul]
      rw [hinv, hPl_ez, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
      have hnorm1 : ((evalRealPolyOp (discPoly twoJ l) (spinJz twoJ))ᴴ *
          evalRealPolyOp (discPoly twoJ l) (spinJz twoJ)).trace = 1 := by
        rw [(evalRealPolyOp_isHermitian (discPoly twoJ l) (spinJz_isHermitian twoJ)).eq]
        rw [show spinJz twoJ = Matrix.diagonal (fun k ↦ (spinM twoJ k : ℂ)) from rfl,
          evalRealPolyOp_diagonal, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
        have h := discPoly_orthonormal twoJ l l
        simp only [↓reduceIte] at h
        exact_mod_cast h
      rw [hnorm1, mul_one, Complex.star_def, Complex.conj_ofReal, sq]
    -- Relate `((Pl (Δ n))ᴴ * Pl (Δ n)).trace` to `∑ k, wignerFn Δ B_kᴴ n * wignerFn Δ B_k n`.
    have hPl_sum_eq : ∀ n : Sphere2,
        ∑ k : Fin (2 * l.val + 1),
          wignerFn Δ (tensorONB twoJ ⟨l, k⟩)ᴴ n * wignerFn Δ (tensorONB twoJ ⟨l, k⟩) n =
        (c l : ℂ) ^ 2 := by
      intro n
      rw [← hPl_norm_const n]
      dsimp [Pl]
      simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Finset.sum_mul,
        Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
        smul_eq_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_eq_single k]
      · rw [tensorONB_orthonormal, if_pos rfl, mul_one]
        unfold wignerFn
        have hstar : star ((tensorONB twoJ ⟨l, k⟩)ᴴ * Δ n).trace =
            (tensorONB twoJ ⟨l, k⟩ * Δ n).trace := by
          rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_conjTranspose, (hherm n).eq, Matrix.trace_mul_comm]
        rw [hstar, mul_comm]
      · intro k' _ hk'
        have hne : (⟨l, k'⟩ : TensorIdx twoJ) ≠ ⟨l, k⟩ := by intro h; exact hk' (by cases h; rfl)
        rw [tensorONB_orthonormal, if_neg hne, mul_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ k) h
    -- Integrate both sides with `sphereMuIntegralC twoJ` and apply `hΔ.tracial`.
    have hW_cont : ∀ A : SpinOp twoJ, Continuous (wignerFn Δ A) := by
      intro A
      unfold wignerFn Matrix.trace Matrix.diag
      simp only [Matrix.mul_apply]
      refine continuous_finset_sum _ fun r _ ↦ continuous_finset_sum _ fun c _ ↦ ?_
      exact continuous_const.mul ((continuous_apply r).comp ((continuous_apply c).comp hcont))
    have hint_eq : ((twoJ : ℂ) + 1) * (c l : ℂ) ^ 2 = ((2 * l.val + 1 : ℕ) : ℂ) := by
      calc ((twoJ : ℂ) + 1) * (c l : ℂ) ^ 2
          = sphereMuIntegralC twoJ (fun _ ↦ (c l : ℂ) ^ 2) := (sphereMuIntegralC_const twoJ _).symm
        _ = sphereMuIntegralC twoJ (fun n ↦ ∑ k : Fin (2 * l.val + 1),
              wignerFn Δ (tensorONB twoJ ⟨l, k⟩)ᴴ n * wignerFn Δ (tensorONB twoJ ⟨l, k⟩) n) := by
            simp_rw [hPl_sum_eq]
        _ = ∑ k : Fin (2 * l.val + 1),
              sphereMuIntegralC twoJ (fun n ↦
                wignerFn Δ (tensorONB twoJ ⟨l, k⟩)ᴴ n * wignerFn Δ (tensorONB twoJ ⟨l, k⟩) n) := by
            exact sphereMuIntegralC_sum Finset.univ _ fun k _ ↦ (hW_cont _).mul (hW_cont _)
        _ = ∑ k : Fin (2 * l.val + 1),
              ((tensorONB twoJ ⟨l, k⟩)ᴴ * tensorONB twoJ ⟨l, k⟩).trace := by
            refine Finset.sum_congr rfl fun k _ ↦ htracial _ _
        _ = ∑ _k : Fin (2 * l.val + 1), (1 : ℂ) := by
            refine Finset.sum_congr rfl fun k _ ↦ by rw [tensorONB_orthonormal, if_pos rfl]
        _ = ((2 * l.val + 1 : ℕ) : ℂ) := by simp
    have hR : ((twoJ : ℝ) + 1) * (c l) ^ 2 = 2 * (l.val : ℝ) + 1 := by
      have h := congr_arg Complex.re hint_eq
      simpa [sq] using h
    have hpos : (0 : ℝ) < (twoJ : ℝ) + 1 := by positivity
    rw [eq_div_iff hpos.ne']
    linarith
  -- Step 5: `trace_one` fixes `c 0 = 1 / √(2j + 1) > 0`, giving `ε 0 = 1`.
  have hc0_pos : 0 < c 0 := by
    have htr := htrace ezS2
    rw [hΔ_ez, Matrix.trace_sum] at htr
    simp only [Matrix.trace_smul, smul_eq_mul] at htr
    have htr_l : ∀ l : Fin (twoJ + 1),
        (evalRealPolyOp (discPoly twoJ l) (spinJz twoJ)).trace =
          if l = 0 then (Real.sqrt ((twoJ : ℝ) + 1) : ℂ) else 0 := by
      intro l
      rw [show spinJz twoJ = Matrix.diagonal (fun k ↦ (spinM twoJ k : ℂ)) from rfl,
        evalRealPolyOp_diagonal, Matrix.trace_diagonal]
      have h0 : ∀ k : Fin (twoJ + 1), Polynomial.eval (spinM twoJ k) (discPoly twoJ 0) =
          1 / Real.sqrt ((twoJ : ℝ) + 1) := by
        intro k
        change Polynomial.eval (spinM twoJ k) (discPoly twoJ ⟨0, Nat.succ_pos twoJ⟩) = _
        rw [discPoly_zero_eq twoJ, Polynomial.eval_C]
      have hsumR : ∑ k : Fin (twoJ + 1), Polynomial.eval (spinM twoJ k) (discPoly twoJ l) =
          Real.sqrt ((twoJ : ℝ) + 1) * (if l = 0 then 1 else 0) := by
        rw [← discPoly_orthonormal twoJ l 0]
        unfold discIP
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [h0 k]
        have hpos : (0 : ℝ) < Real.sqrt ((twoJ : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
        field_simp [hpos.ne']
      split_ifs with hl0
      · subst hl0
        simp only [↓reduceIte, mul_one] at hsumR
        exact_mod_cast hsumR
      · simp only [hl0, ↓reduceIte, mul_zero] at hsumR
        exact_mod_cast hsumR
    simp_rw [htr_l] at htr
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at htr
    have hR : c 0 * Real.sqrt ((twoJ : ℝ) + 1) = 1 := by
      have h := congr_arg Complex.re htr
      simpa using h
    have hsq_pos : (0 : ℝ) < Real.sqrt ((twoJ : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    nlinarith
  -- Step 6: Construct `ε : SignVector twoJ` and conclude existence & uniqueness.
  let ε : SignVector twoJ :=
    ⟨fun l ↦ if 0 ≤ c l then 1 else -1,
      ⟨by simp [hc0_pos.le], fun l ↦ by dsimp only; split_ifs <;> simp⟩⟩
  have hc_eq : ∀ l : Fin (twoJ + 1),
      c l = ε.1 l * Real.sqrt ((2 * (l.val : ℝ) + 1) / ((twoJ : ℝ) + 1)) := by
    intro l
    have hsq := hc_sq l
    have habs : |c l| = Real.sqrt ((2 * (l.val : ℝ) + 1) / ((twoJ : ℝ) + 1)) := by
      rw [← Real.sqrt_sq_eq_abs, hsq]
    dsimp [ε]
    split_ifs with hnn
    · rw [one_mul, ← habs, abs_of_nonneg hnn]
    · rw [neg_one_mul, ← habs, abs_of_neg (lt_of_not_ge hnn), neg_neg]
  refine ⟨ε, ?_, ?_⟩
  · funext n
    rw [hΔ_eq n]
    unfold generalSWKernel
    refine Finset.sum_congr rfl fun l _ ↦ by rw [hc_eq l]
  · intro ε' hε'
    exact generalSWKernel_injective twoJ (hε'.symm.trans (by
      funext n
      rw [hΔ_eq n]
      unfold generalSWKernel
      refine Finset.sum_congr rfl fun l _ ↦ by rw [hc_eq l]))

/-- **Exhaustiveness of the `2^{2j}` Stratonovich–Weyl Kernels on `S²`** (Remark, p. 7):
Every kernel `Δ : S² → ℒ_sa(ℋ_j)` satisfying `IsSphericalSWKernel twoJ Δ` equals
`generalSWKernel twoJ ε` for a unique sign vector `ε : SignVector twoJ`. -/
theorem spherical_sw_kernel_exhaustive (twoJ : ℕ) (Δ : Sphere2 → SpinOp twoJ)
    (hΔ : IsSphericalSWKernel twoJ Δ) :
    ∃! ε : SignVector twoJ, Δ = generalSWKernel twoJ ε := by
  have hcont : Continuous Δ := continuous_matrix fun r c ↦ by
    obtain ⟨P, _, hP⟩ := hΔ.poly_deg (Matrix.single c r (1 : ℂ))
    have hEq : (fun n : Sphere2 ↦ Δ n r c) =
        fun n : Sphere2 ↦ MvPolynomial.eval (fun i ↦ (n.1 i : ℂ)) P := by
      funext n
      rw [← hP n]
      unfold wignerFn Matrix.trace Matrix.diag
      simp only [Matrix.mul_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single c]
      · rw [Finset.sum_eq_single r]
        · simp
        · intro j _ hj; simp [hj.symm]
        · intro h; exact absurd (Finset.mem_univ r) h
      · intro i _ hi
        exact Finset.sum_eq_zero fun j _ ↦ by simp [hi.symm]
      · intro h; exact absurd (Finset.mem_univ c) h
    rw [hEq]
    have hcoord : Continuous (fun n : Sphere2 ↦ fun i : Fin 3 ↦ (n.1 i : ℂ)) :=
      continuous_pi fun i ↦ Complex.continuous_ofReal.comp
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val)
    exact (MvPolynomial.continuous_eval P).comp hcoord
  exact spherical_sw_kernel_exhaustive_of_minimal twoJ Δ hcont
    hΔ.hermitian hΔ.trace_one hΔ.covariant hΔ.tracial

end Hudson
