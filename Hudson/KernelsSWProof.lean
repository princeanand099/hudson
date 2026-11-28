/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import ChallengeDefs
import Hudson.Basic
import Hudson.RotHelpers
import Hudson.SphereIntegral
import Hudson.KernelsPoly
import Hudson.KernelsTensors

/-!
# Equivariant Proof of All 7 Stratonovich–Weyl Axioms for `generalSWKernel`

Proves `adCasimir_conj`, `isSphericalPoly_generalSWKernel_entry`,
`continuous_generalSWKernel_entry`, and `isSphericalSWKernel_general`.
-/

open scoped Matrix ComplexConjugate BigOperators Polynomial

namespace Hudson

lemma adCasimir_conj {twoJ : ℕ} (a : Sphere2) (θ : ℝ) (A : SpinOp twoJ) :
    adCasimir (spinRot twoJ a.1 θ * A * (spinRot twoJ a.1 θ)ᴴ) =
      spinRot twoJ a.1 θ * adCasimir A * (spinRot twoJ a.1 θ)ᴴ := by
  set U := spinRot twoJ a.1 θ
  have hU_mul : Uᴴ * U = 1 := spinRot_conjTranspose_mul_self twoJ a θ
  let e : Fin 3 → Sphere2 := ![exS2, eyS2, ezS2]
  let J : Fin 3 → SpinOp twoJ := ![spinJx twoJ, spinJy twoJ, spinJz twoJ]
  have hdot_e : ∀ j : Fin 3, spinDotJ twoJ (e j).1 = J j := fun j ↦ by
    fin_cases j <;> simp [e, J, spinDotJ, exS2, eyS2, ezS2, mkVec3]
  let R : Fin 3 → Fin 3 → ℝ := fun i j ↦ rodriguesVec a θ (e j).1 i
  have hR_orth_cols : ∀ j k : Fin 3, ∑ i : Fin 3, R i j * R i k = if j = k then 1 else 0 := by
    intro j k
    have hdot : dot3 (rodriguesVec a θ (e j).1) (rodriguesVec a θ (e k).1) = dot3 (e j).1 (e k).1 :=
      rodriguesVec_dot3 a θ (e j).1 (e k).1
    have hlhs : ∑ i : Fin 3, R i j * R i k = dot3 (rodriguesVec a θ (e j).1) (rodriguesVec a θ (e k).1) := by
      rw [Fin.sum_univ_three]; rfl
    rw [hlhs, hdot]
    fin_cases j <;> fin_cases k <;> simp [e, dot3, exS2, eyS2, ezS2, mkVec3]
  have hR_orth_rows : ∀ i i' : Fin 3, ∑ j : Fin 3, R i j * R i' j = if i = i' then 1 else 0 := by
    let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of R
    have hMtM : Mᵀ * M = 1 := by
      ext j k; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply, M]
      exact hR_orth_cols j k
    have hMMt : M * Mᵀ = 1 := mul_eq_one_comm.mp hMtM
    intro i i'
    have h := congr_fun (congr_fun hMMt i) i'
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply, M] using h
  have hconj_J : ∀ j : Fin 3, U * J j * Uᴴ = ∑ i : Fin 3, (R i j : ℂ) • J i := by
    intro j
    rw [← hdot_e j, spinRot_conj_spinDotJ]
    rw [Fin.sum_univ_three]
    simp only [spinDotJ, R, J, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hconj_ad : ∀ (X B : SpinOp twoJ),
      U * adOp X B * Uᴴ = adOp (U * X * Uᴴ) (U * B * Uᴴ) := fun X B ↦ by
    unfold adOp
    rw [Matrix.mul_sub, Matrix.sub_mul]
    have h1 : U * (X * B) * Uᴴ = (U * X * Uᴴ) * (U * B * Uᴴ) := by
      calc U * (X * B) * Uᴴ = U * X * (1 * B) * Uᴴ := by rw [one_mul]
        _ = U * X * ((Uᴴ * U) * B) * Uᴴ := by rw [hU_mul]
        _ = (U * X * Uᴴ) * (U * B * Uᴴ) := by noncomm_ring
    have h2 : U * (B * X) * Uᴴ = (U * B * Uᴴ) * (U * X * Uᴴ) := by
      calc U * (B * X) * Uᴴ = U * B * (1 * X) * Uᴴ := by rw [one_mul]
        _ = U * B * ((Uᴴ * U) * X) * Uᴴ := by rw [hU_mul]
        _ = (U * B * Uᴴ) * (U * X * Uᴴ) := by noncomm_ring
    rw [h1, h2]
  have hcas_sum : ∀ B : SpinOp twoJ, adCasimir B = ∑ j : Fin 3, adOp (J j) (adOp (J j) B) := fun B ↦ by
    rw [Fin.sum_univ_three]; rfl
  rw [hcas_sum A, Matrix.mul_sum, Matrix.sum_mul]
  have hterm : ∀ j : Fin 3,
      U * adOp (J j) (adOp (J j) A) * Uᴴ =
        ∑ i : Fin 3, ∑ i' : Fin 3, ((R i j * R i' j : ℝ) : ℂ) • adOp (J i) (adOp (J i') (U * A * Uᴴ)) := by
    intro j
    rw [hconj_ad, hconj_ad, hconj_J j]
    have hlin1 : ∀ B : SpinOp twoJ,
        adOp (∑ i : Fin 3, (R i j : ℂ) • J i) B = ∑ i : Fin 3, (R i j : ℂ) • adOp (J i) B := fun B ↦ by
      rw [Fin.sum_univ_three, Fin.sum_univ_three, adOp_add_left, adOp_add_left,
        adOp_smul_left, adOp_smul_left, adOp_smul_left]
    rw [hlin1, hlin1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hlin2 : adOp (J i) (∑ i' : Fin 3, (R i' j : ℂ) • adOp (J i') (U * A * Uᴴ)) =
        ∑ i' : Fin 3, (R i' j : ℂ) • adOp (J i) (adOp (J i') (U * A * Uᴴ)) := by
      rw [Fin.sum_univ_three, Fin.sum_univ_three, adOp_add, adOp_add, adOp_smul, adOp_smul, adOp_smul]
    rw [hlin2, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i' _ ↦ ?_
    rw [smul_smul, Complex.ofReal_mul]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  conv_rhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [hcas_sum (U * A * Uᴴ)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · rw [← Finset.sum_smul]
    have h1 : ∑ j : Fin 3, ((R i j * R i j : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_sum, hR_orth_rows i i, if_pos rfl, Complex.ofReal_one]
    rw [h1, one_smul]
  · intro i' _ hi'
    rw [← Finset.sum_smul]
    have h0 : ∑ j : Fin 3, ((R i j * R i' j : ℝ) : ℂ) = 0 := by
      rw [← Complex.ofReal_sum, hR_orth_rows i i', if_neg hi'.symm, Complex.ofReal_zero]
    rw [h0, zero_smul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma hasDerivAt_spinRot_zero (twoJ : ℕ) (a : Sphere2) :
    HasDerivAt (fun θ : ℝ ↦ spinRot twoJ a.1 θ) ((-Complex.I) • spinDotJ twoJ a.1) 0 := by
  simpa [spinRot_zero, mul_one] using hasDerivAt_spinRot twoJ a.1 0

lemma isSphericalPoly_spinDotJ_pow (twoJ k : ℕ) (r c : Fin (twoJ + 1)) :
    IsSphericalPoly k (fun n : Sphere2 ↦ (spinDotJ twoJ n.1 ^ k) r c) := by
  induction k generalizing r c with
  | zero =>
    refine ⟨MvPolynomial.C ((1 : SpinOp twoJ) r c), by simp, fun n ↦ by simp⟩
  | succ m ih =>
    have hlin : ∀ i j : Fin (twoJ + 1), IsSphericalPoly 1 (fun n : Sphere2 ↦ spinDotJ twoJ n.1 i j) := by
      intro i j
      refine ⟨MvPolynomial.C (spinJx twoJ i j) * MvPolynomial.X 0 +
          MvPolynomial.C (spinJy twoJ i j) * MvPolynomial.X 1 +
          MvPolynomial.C (spinJz twoJ i j) * MvPolynomial.X 2, ?_, fun n ↦ ?_⟩
      · have hdeg : ∀ (a : ℂ) (idx : Fin 3), (MvPolynomial.C a * MvPolynomial.X idx : MvPolynomial (Fin 3) ℂ).totalDegree ≤ 1 := by
          intro a idx
          calc _ ≤ (MvPolynomial.C a : MvPolynomial (Fin 3) ℂ).totalDegree +
                  (MvPolynomial.X idx : MvPolynomial (Fin 3) ℂ).totalDegree := MvPolynomial.totalDegree_mul _ _
            _ ≤ 0 + 1 := by simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
            _ = 1 := zero_add 1
        exact (MvPolynomial.totalDegree_add _ _).trans (max_le ((MvPolynomial.totalDegree_add _ _).trans (max_le (hdeg _ 0) (hdeg _ 1))) (hdeg _ 2))
      · unfold spinDotJ
        simp [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, mul_comm]
    choose Qm hQm_deg hQm_eq using fun j ↦ ih r j
    choose Q1 hQ1_deg hQ1_eq using fun j ↦ hlin j c
    refine ⟨∑ j : Fin (twoJ + 1), Qm j * Q1 j, ?_, fun n ↦ ?_⟩
    · refine (MvPolynomial.totalDegree_finset_sum _ _).trans (Finset.sup_le fun j _ ↦ ?_)
      calc (Qm j * Q1 j).totalDegree ≤ (Qm j).totalDegree + (Q1 j).totalDegree := MvPolynomial.totalDegree_mul _ _
        _ ≤ m + 1 := Nat.add_le_add (hQm_deg j) (hQ1_deg j)
    · rw [pow_succ, Matrix.mul_apply, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, ← hQm_eq j n, ← hQ1_eq j n]

lemma isSphericalPoly_generalSWKernel_entry (twoJ : ℕ) (ε : SignVector twoJ) (r c : Fin (twoJ + 1)) :
    IsSphericalPoly twoJ (fun n : Sphere2 ↦ generalSWKernel twoJ ε n r c) := by
  have hpoly_deg : ∀ (p : ℝ[X]), p.natDegree ≤ twoJ →
      IsSphericalPoly twoJ (fun n : Sphere2 ↦ evalRealPolyOp p (spinDotJ twoJ n.1) r c) := by
    intro p hp
    have hpow_le : ∀ k : ℕ, k ≤ twoJ →
        ∃ Q : MvPolynomial (Fin 3) ℂ, Q.totalDegree ≤ twoJ ∧
          ∀ n : Sphere2, (spinDotJ twoJ n.1 ^ k) r c = MvPolynomial.eval (fun i ↦ (n.1 i : ℂ)) Q := by
      intro k hk
      obtain ⟨Q, hQdeg, hQ⟩ := isSphericalPoly_spinDotJ_pow twoJ k r c
      exact ⟨Q, hQdeg.trans hk, hQ⟩
    choose Qk hQk_deg hQk_eq using fun (k : Fin (twoJ + 1)) ↦ hpow_le k.val (Nat.le_of_lt_succ k.isLt)
    refine ⟨∑ k : Fin (twoJ + 1), MvPolynomial.C (p.coeff k.val : ℂ) * Qk k, ?_, fun n ↦ ?_⟩
    · refine (MvPolynomial.totalDegree_finset_sum _ _).trans (Finset.sup_le fun k _ ↦ ?_)
      calc (MvPolynomial.C (p.coeff k.val : ℂ) * Qk k).totalDegree
          ≤ (MvPolynomial.C (p.coeff k.val : ℂ) : MvPolynomial (Fin 3) ℂ).totalDegree + (Qk k).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
        _ ≤ 0 + twoJ := Nat.add_le_add (by simp) (hQk_deg k)
        _ = twoJ := zero_add _
    · unfold evalRealPolyOp
      have hsum_p : Polynomial.map (algebraMap ℝ ℂ) p =
          ∑ k : Fin (twoJ + 1), Polynomial.C (p.coeff k.val : ℂ) * Polynomial.X ^ k.val := by
        ext d
        rw [Polynomial.coeff_map, Polynomial.finset_sum_coeff]
        by_cases hd : d < twoJ + 1
        · let kd : Fin (twoJ + 1) := ⟨d, hd⟩
          rw [Finset.sum_eq_single kd]
          · simp [kd, Polynomial.coeff_C_mul_X_pow]
          · intro k _ hkd
            have hne : d ≠ k.val := fun h ↦ hkd (Fin.ext h.symm)
            simp [Polynomial.coeff_C_mul_X_pow, hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · have hzero : p.coeff d = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          rw [hzero, map_zero]
          refine (Finset.sum_eq_zero fun k _ ↦ ?_).symm
          have hne : d ≠ k.val := by omega
          simp [Polynomial.coeff_C_mul_X_pow, hne]
      rw [hsum_p, map_sum, Matrix.sum_apply, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
        Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, one_mul, Matrix.smul_apply, smul_eq_mul,
        map_mul, MvPolynomial.eval_C, ← hQk_eq k n]
  choose Ql hQl_deg hQl_eq using fun l : Fin (twoJ + 1) ↦ hpoly_deg (discPoly twoJ l) (by rw [discPoly_natDegree]; omega)
  refine ⟨∑ l : Fin (twoJ + 1),
      MvPolynomial.C (((ε.1 l : ℝ) * Real.sqrt ((2 * (l.val : ℝ) + 1) / ((twoJ : ℝ) + 1)) : ℝ) : ℂ) * Ql l,
      ?_, fun n ↦ ?_⟩
  · refine (MvPolynomial.totalDegree_finset_sum _ _).trans (Finset.sup_le fun l _ ↦ ?_)
    calc _ ≤ 0 + twoJ := Nat.add_le_add (by simp) (hQl_deg l)
      _ = twoJ := zero_add _
  · unfold generalSWKernel
    rw [Matrix.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Matrix.smul_apply, smul_eq_mul, map_mul, MvPolynomial.eval_C, ← hQl_eq l n]

lemma continuous_generalSWKernel_entry (twoJ : ℕ) (ε : SignVector twoJ) (r c : Fin (twoJ + 1)) :
    Continuous (fun n : Sphere2 ↦ generalSWKernel twoJ ε n r c) := by
  obtain ⟨Q, _, hQ⟩ := isSphericalPoly_generalSWKernel_entry twoJ ε r c
  have hQ_cont : Continuous (fun n : Sphere2 ↦ MvPolynomial.eval (fun i ↦ (n.1 i : ℂ)) Q) := by
    induction Q using MvPolynomial.induction_on with
    | C a => simpa using continuous_const
    | add p q ihp ihq => simpa only [map_add] using ihp.add ihq
    | mul_X p k ihp =>
      simpa only [map_mul, MvPolynomial.eval_X] using ihp.mul
        (Complex.continuous_ofReal.comp ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp continuous_subtype_val))
  exact hQ_cont.congr fun n ↦ (hQ n).symm

set_option maxHeartbeats 1200000 in
/-- Every `generalSWKernel twoJ ε` satisfies all 7 Stratonovich–Weyl axioms. -/
theorem isSphericalSWKernel_general (twoJ : ℕ) (ε : SignVector twoJ) :
    IsSphericalSWKernel twoJ (generalSWKernel twoJ ε) := by
  let Δ := generalSWKernel twoJ ε
  have hcov : ∀ (a : Sphere2) (θ : ℝ) (n : Sphere2),
      spinRot twoJ a.1 θ * Δ n * (spinRot twoJ a.1 θ)ᴴ = Δ (rodriguesS2 a θ n) := by
    intro a θ n
    dsimp [Δ, generalSWKernel]
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, evalRealPolyOp_conj _ _ _
      (spinRot_mul_conjTranspose_self twoJ a θ) (spinRot_conjTranspose_mul_self twoJ a θ),
      spinRot_conj_spinDotJ]
    rfl
  have hherm : ∀ n : Sphere2, (Δ n).IsHermitian := by
    intro n
    dsimp [Δ, generalSWKernel]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      (evalRealPolyOp_isHermitian _ (spinDotJ_isHermitian twoJ n.1)).eq]
  have htrace_ez : (Δ ezS2).trace = 1 := by
    dsimp [Δ, generalSWKernel]
    rw [spinDotJ_ez, Matrix.trace_sum]
    rw [Finset.sum_eq_single (0 : Fin (twoJ + 1))]
    · rw [Matrix.trace_smul, smul_eq_mul, discPoly_zero_eq, evalRealPolyOp_diagonal, Matrix.trace_diagonal]
      simp only [Polynomial.eval_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hε0 : ε.1 0 = 1 := ε.2.1
      rw [hε0]
      have hpos : (0 : ℝ) < (twoJ : ℝ) + 1 := by positivity
      have hrt_pos : 0 < Real.sqrt ((twoJ : ℝ) + 1) := Real.sqrt_pos.mpr hpos
      have hsq : Real.sqrt ((twoJ : ℝ) + 1) ^ 2 = (twoJ : ℝ) + 1 := Real.sq_sqrt hpos.le
      have hreal : (1 : ℝ) * Real.sqrt ((2 * (0 : ℝ) + 1) / ((twoJ : ℝ) + 1)) *
          (((twoJ + 1 : ℕ) : ℝ) * (1 / Real.sqrt ((twoJ : ℝ) + 1))) = 1 := by
        rw [show (2 * (0 : ℝ) + 1) / ((twoJ : ℝ) + 1) = 1 / ((twoJ : ℝ) + 1) by ring,
          Real.sqrt_div zero_le_one, Real.sqrt_one]
        push_cast; field_simp [hrt_pos.ne']; linarith [hsq]
      have hlhs : ((((1 : ℝ) * Real.sqrt ((2 * ((0 : Fin (twoJ + 1)).val : ℝ) + 1) / ((twoJ : ℝ) + 1)) : ℝ) : ℂ) *
          (((twoJ + 1 : ℕ) : ℂ) * ((1 / Real.sqrt ((twoJ : ℝ) + 1) : ℝ) : ℂ))) =
          (((1 : ℝ) * Real.sqrt ((2 * (0 : ℝ) + 1) / ((twoJ : ℝ) + 1)) *
            (((twoJ + 1 : ℕ) : ℝ) * (1 / Real.sqrt ((twoJ : ℝ) + 1))) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hlhs, hreal, Complex.ofReal_one]
    · intro l _ hl0
      rw [Matrix.trace_smul, smul_eq_mul, evalRealPolyOp_diagonal, Matrix.trace_diagonal]
      have horth := discPoly_orthonormal twoJ l 0
      rw [if_neg hl0] at horth
      unfold discIP at horth
      have h0eq : ∀ m : Fin (twoJ + 1), Polynomial.eval (spinM twoJ m) (discPoly twoJ 0) =
          1 / Real.sqrt ((twoJ : ℝ) + 1) := fun m ↦ by
        rw [discPoly_zero_eq, Polynomial.eval_C]
      simp_rw [h0eq] at horth
      rw [← Finset.sum_mul] at horth
      have hne : (1 / Real.sqrt ((twoJ : ℝ) + 1) : ℝ) ≠ 0 := by positivity
      have hsum0 : ∑ m : Fin (twoJ + 1), Polynomial.eval (spinM twoJ m) (discPoly twoJ l) = 0 :=
        (mul_eq_zero.mp horth).resolve_right hne
      have hsum0C : ∑ m : Fin (twoJ + 1), ((Polynomial.eval (spinM twoJ m) (discPoly twoJ l) : ℝ) : ℂ) = 0 := by
        exact_mod_cast hsum0
      rw [hsum0C, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have htrace : ∀ n : Sphere2, (Δ n).trace = 1 := by
    intro n
    obtain ⟨a, θ, haθ⟩ := exists_rodrigues_ez_eq n
    have hro : rodriguesS2 a θ ezS2 = n := Subtype.ext haθ
    rw [← hro, ← hcov a θ ezS2, Matrix.trace_mul_cycle, spinRot_conjTranspose_mul_self, one_mul, htrace_ez]
  have hsq_ez : (Δ ezS2 * Δ ezS2).trace = ((twoJ : ℂ) + 1) := by
    dsimp [Δ, generalSWKernel]
    rw [spinDotJ_ez, Matrix.sum_mul, Matrix.trace_sum]
    have hinner : ∀ l : Fin (twoJ + 1),
        ((((ε.1 l : ℝ) * Real.sqrt ((2 * (l.val : ℝ) + 1) / ((twoJ : ℝ) + 1)) : ℝ) : ℂ) •
          evalRealPolyOp (discPoly twoJ l) (spinJz twoJ) *
          ∑ l' : Fin (twoJ + 1),
            (((ε.1 l' : ℝ) * Real.sqrt ((2 * (l'.val : ℝ) + 1) / ((twoJ : ℝ) + 1)) : ℝ) : ℂ) •
              evalRealPolyOp (discPoly twoJ l') (spinJz twoJ)).trace =
        (((2 * (l.val : ℝ) + 1) / ((twoJ : ℝ) + 1) : ℝ) : ℂ) := by
      intro l
      rw [Matrix.mul_sum, Matrix.trace_sum, Finset.sum_eq_single l]
      · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
          smul_eq_mul, evalRealPolyOp_diagonal, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
        have h1 : ∑ m : Fin (twoJ + 1),
            ((Polynomial.eval (spinM twoJ m) (discPoly twoJ l) : ℝ) : ℂ) *
            ((Polynomial.eval (spinM twoJ m) (discPoly twoJ l) : ℝ) : ℂ) = 1 := by
          have h := discPoly_orthonormal twoJ l l
          rw [if_pos rfl] at h; unfold discIP at h; exact_mod_cast h
        rw [h1, mul_one, ← Complex.ofReal_mul]
        congr 1
        have hεsq : (ε.1 l) ^ 2 = 1 := by rcases ε.2.2 l with h | h <;> rw [h] <;> norm_num
        have hsq := Real.mul_self_sqrt (by positivity : 0 ≤ (2 * (l.val : ℝ) + 1) / ((twoJ : ℝ) + 1))
        calc (ε.1 l * Real.sqrt ((2 * (l.val : ℝ) + 1) / ((twoJ : ℝ) + 1))) *
              (ε.1 l * Real.sqrt ((2 * (l.val : ℝ) + 1) / ((twoJ : ℝ) + 1)))
            = (ε.1 l) ^ 2 * (Real.sqrt ((2 * (l.val : ℝ) + 1) / ((twoJ : ℝ) + 1)) *
                Real.sqrt ((2 * (l.val : ℝ) + 1) / ((twoJ : ℝ) + 1))) := by ring
          _ = (2 * (l.val : ℝ) + 1) / ((twoJ : ℝ) + 1) := by rw [hεsq, hsq, one_mul]
      · intro l' _ hll'
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
          smul_eq_mul, evalRealPolyOp_diagonal, evalRealPolyOp_diagonal, Matrix.diagonal_mul_diagonal,
          Matrix.trace_diagonal]
        have h0 : ∑ m : Fin (twoJ + 1),
            ((Polynomial.eval (spinM twoJ m) (discPoly twoJ l) : ℝ) : ℂ) *
            ((Polynomial.eval (spinM twoJ m) (discPoly twoJ l') : ℝ) : ℂ) = 0 := by
          have h := discPoly_orthonormal twoJ l l'
          rw [if_neg hll'.symm] at h; unfold discIP at h; exact_mod_cast h
        rw [h0, mul_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
    rw [← Complex.ofReal_sum]
    have hsumR : ∑ l : Fin (twoJ + 1), (2 * (l.val : ℝ) + 1) / ((twoJ : ℝ) + 1) = (twoJ : ℝ) + 1 := by
      rw [← Finset.sum_div]
      have hnum : ∑ l : Fin (twoJ + 1), (2 * (l.val : ℝ) + 1) = ((twoJ : ℝ) + 1) ^ 2 := by
        have hnat : ∑ l : Fin (twoJ + 1), (2 * l.val + 1) = (twoJ + 1) ^ 2 := by
          have h := card_tensorIdx twoJ
          rw [Fintype.card_sigma] at h
          simpa only [Fintype.card_fin] using h
        exact_mod_cast hnat
      rw [hnum, sq, mul_div_cancel_right₀ _ (by positivity)]
    rw [hsumR]; push_cast; rfl
  have hsq : ∀ n : Sphere2, (Δ n * Δ n).trace = ((twoJ : ℂ) + 1) := by
    intro n
    obtain ⟨a, θ, haθ⟩ := exists_rodrigues_ez_eq n
    have hro : rodriguesS2 a θ ezS2 = n := Subtype.ext haθ
    rw [← hro, ← hcov a θ ezS2]
    have hprod : (spinRot twoJ a.1 θ * Δ ezS2 * (spinRot twoJ a.1 θ)ᴴ) *
        (spinRot twoJ a.1 θ * Δ ezS2 * (spinRot twoJ a.1 θ)ᴴ) =
        spinRot twoJ a.1 θ * (Δ ezS2 * Δ ezS2) * (spinRot twoJ a.1 θ)ᴴ := by
      calc _ = spinRot twoJ a.1 θ * Δ ezS2 * ((spinRot twoJ a.1 θ)ᴴ * spinRot twoJ a.1 θ) *
            Δ ezS2 * (spinRot twoJ a.1 θ)ᴴ := by noncomm_ring
        _ = spinRot twoJ a.1 θ * Δ ezS2 * 1 * Δ ezS2 * (spinRot twoJ a.1 θ)ᴴ := by
            rw [spinRot_conjTranspose_mul_self]
        _ = _ := by noncomm_ring
    rw [hprod, Matrix.trace_mul_cycle, spinRot_conjTranspose_mul_self, one_mul, hsq_ez]
  have hmu_add : ∀ (F G : Sphere2 → ℂ), Continuous F → Continuous G →
      sphereMuIntegralC twoJ (fun n ↦ F n + G n) = sphereMuIntegralC twoJ F + sphereMuIntegralC twoJ G := by
    intro F G hF hG
    unfold sphereMuIntegralC
    have hinner : ∀ u : ℝ,
        ∫ φ in (0 : ℝ)..(2 * Real.pi), (F (spherePtS2 u φ) + G (spherePtS2 u φ)) =
        (∫ φ in (0 : ℝ)..(2 * Real.pi), F (spherePtS2 u φ)) +
        (∫ φ in (0 : ℝ)..(2 * Real.pi), G (spherePtS2 u φ)) := fun u ↦
      intervalIntegral.integral_add
        ((hF.comp (continuous_spherePtS2.comp (continuous_const.prodMk continuous_id))).intervalIntegrable
          (μ := MeasureTheory.volume) 0 (2 * Real.pi))
        ((hG.comp (continuous_spherePtS2.comp (continuous_const.prodMk continuous_id))).intervalIntegrable
          (μ := MeasureTheory.volume) 0 (2 * Real.pi))
    simp_rw [hinner]
    have hcF : Continuous (fun u : ℝ ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi), F (spherePtS2 u φ)) := by
      have hre := continuous_intervalIntegral_of_continuous (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
        (Complex.continuous_re.comp (hF.comp continuous_spherePtS2))
      have him := continuous_intervalIntegral_of_continuous (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
        (Complex.continuous_im.comp (hF.comp continuous_spherePtS2))
      have hEq : (fun u : ℝ ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi), F (spherePtS2 u φ)) =
          fun u ↦ ((∫ φ in (0 : ℝ)..(2 * Real.pi), (F (spherePtS2 u φ)).re : ℝ) : ℂ) +
            ((∫ φ in (0 : ℝ)..(2 * Real.pi), (F (spherePtS2 u φ)).im : ℝ) : ℂ) * Complex.I := by
        funext u
        have hi := (hF.comp (continuous_spherePtS2.comp (continuous_const.prodMk continuous_id))).intervalIntegrable
          (μ := MeasureTheory.volume) 0 (2 * Real.pi)
        have h1 := Complex.reCLM.intervalIntegral_comp_comm hi
        have h2 := Complex.imCLM.intervalIntegral_comp_comm hi
        simp only [Complex.reCLM_apply, Complex.imCLM_apply] at h1 h2
        apply Complex.ext <;> simp [h1, h2]
      rw [hEq]; exact (Complex.continuous_ofReal.comp hre).add ((Complex.continuous_ofReal.comp him).mul continuous_const)
    have hcG : Continuous (fun u : ℝ ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi), G (spherePtS2 u φ)) := by
      have hre := continuous_intervalIntegral_of_continuous (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
        (Complex.continuous_re.comp (hG.comp continuous_spherePtS2))
      have him := continuous_intervalIntegral_of_continuous (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
        (Complex.continuous_im.comp (hG.comp continuous_spherePtS2))
      have hEq : (fun u : ℝ ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi), G (spherePtS2 u φ)) =
          fun u ↦ ((∫ φ in (0 : ℝ)..(2 * Real.pi), (G (spherePtS2 u φ)).re : ℝ) : ℂ) +
            ((∫ φ in (0 : ℝ)..(2 * Real.pi), (G (spherePtS2 u φ)).im : ℝ) : ℂ) * Complex.I := by
        funext u
        have hi := (hG.comp (continuous_spherePtS2.comp (continuous_const.prodMk continuous_id))).intervalIntegrable
          (μ := MeasureTheory.volume) 0 (2 * Real.pi)
        have h1 := Complex.reCLM.intervalIntegral_comp_comm hi
        have h2 := Complex.imCLM.intervalIntegral_comp_comm hi
        simp only [Complex.reCLM_apply, Complex.imCLM_apply] at h1 h2
        apply Complex.ext <;> simp [h1, h2]
      rw [hEq]; exact (Complex.continuous_ofReal.comp hre).add ((Complex.continuous_ofReal.comp him).mul continuous_const)
    rw [intervalIntegral.integral_add (hcF.intervalIntegrable (μ := MeasureTheory.volume) (-1) 1)
      (hcG.intervalIntegrable (μ := MeasureTheory.volume) (-1) 1)]
    ring
  have hmu_const_mul : ∀ (c : ℂ) (F : Sphere2 → ℂ),
      sphereMuIntegralC twoJ (fun n ↦ c * F n) = c * sphereMuIntegralC twoJ F := by
    intro c F
    unfold sphereMuIntegralC
    simp_rw [intervalIntegral.integral_const_mul]
    ring
  have hmu_sum : ∀ {ι : Type*} (s : Finset ι) (F : ι → Sphere2 → ℂ),
      (∀ i ∈ s, Continuous (F i)) →
      sphereMuIntegralC twoJ (fun n ↦ ∑ i ∈ s, F i n) = ∑ i ∈ s, sphereMuIntegralC twoJ (F i) := by
    intro ι s F hF
    classical
    induction s using Finset.induction_on with
    | empty => simp [sphereMuIntegralC]
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [hmu_add _ _ (hF a (Finset.mem_insert_self a s))
        (continuous_finset_sum s fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)),
        ih (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))]
  have hmu_const : ∀ c : ℂ, sphereMuIntegralC twoJ (fun _ ↦ c) = ((twoJ : ℂ) + 1) * c := by
    intro c
    unfold sphereMuIntegralC
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have h1m1 : ((1 : ℝ) - (-1 : ℝ)) = 2 := by norm_num
    rw [h1m1]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast; field_simp [hpi]; ring
  have hres : ∀ r c : Fin (twoJ + 1), sphereMuIntegralC twoJ (fun n ↦ Δ n r c) = (1 : SpinOp twoJ) r c := by
    let M : SpinOp twoJ := fun r c ↦ sphereMuIntegralC twoJ (fun n ↦ Δ n r c)
    have hM_comm_rot : ∀ (a : Sphere2) (θ : ℝ), spinRot twoJ a.1 θ * M = M * spinRot twoJ a.1 θ := by
      intro a θ
      have hconj : spinRot twoJ a.1 θ * M * (spinRot twoJ a.1 θ)ᴴ = M := by
        ext r c
        have h1' : sphereMuIntegralC twoJ (fun n ↦ (spinRot twoJ a.1 θ * Δ n * (spinRot twoJ a.1 θ)ᴴ) r c) =
            (spinRot twoJ a.1 θ * M * (spinRot twoJ a.1 θ)ᴴ) r c := by
          simp only [Matrix.mul_apply, Finset.sum_mul]
          rw [hmu_sum _ _ (fun k _ ↦ continuous_finset_sum _ fun l _ ↦
            (continuous_const.mul (continuous_generalSWKernel_entry twoJ ε l k)).mul continuous_const)]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hmu_sum _ _ (fun l _ ↦ (continuous_const.mul (continuous_generalSWKernel_entry twoJ ε l k)).mul continuous_const)]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          have hpull : (fun n : Sphere2 ↦ spinRot twoJ a.1 θ r l * Δ n l k * (spinRot twoJ a.1 θ)ᴴ k c) =
              fun n ↦ (spinRot twoJ a.1 θ r l * (spinRot twoJ a.1 θ)ᴴ k c) * Δ n l k := by
            funext n; ring
          rw [hpull, hmu_const_mul]; dsimp [M]; ring
        rw [← h1']
        simp_rw [hcov a θ]
        exact sphereMuIntegralC_rodriguesS2 twoJ a θ (continuous_generalSWKernel_entry twoJ ε r c)
      calc spinRot twoJ a.1 θ * M = spinRot twoJ a.1 θ * M * 1 := (mul_one _).symm
        _ = spinRot twoJ a.1 θ * M * ((spinRot twoJ a.1 θ)ᴴ * spinRot twoJ a.1 θ) := by
            rw [spinRot_conjTranspose_mul_self]
        _ = (spinRot twoJ a.1 θ * M * (spinRot twoJ a.1 θ)ᴴ) * spinRot twoJ a.1 θ := by noncomm_ring
        _ = M * spinRot twoJ a.1 θ := by rw [hconj]
    have hM_comm_dotJ : ∀ a : Sphere2, spinDotJ twoJ a.1 * M = M * spinDotJ twoJ a.1 := by
      intro a
      have hd1 : HasDerivAt (fun θ : ℝ ↦ spinRot twoJ a.1 θ * M)
          (((-Complex.I) • spinDotJ twoJ a.1) * M) 0 :=
        (hasDerivAt_spinRot_zero twoJ a).mul_const M
      have hd2 : HasDerivAt (fun θ : ℝ ↦ M * spinRot twoJ a.1 θ)
          (M * ((-Complex.I) • spinDotJ twoJ a.1)) 0 :=
        (hasDerivAt_spinRot_zero twoJ a).const_mul M
      have heq_fn : (fun θ : ℝ ↦ spinRot twoJ a.1 θ * M) = fun θ ↦ M * spinRot twoJ a.1 θ :=
        funext (hM_comm_rot a)
      rw [heq_fn] at hd1
      have hder := hd1.unique hd2
      rw [Matrix.smul_mul, Matrix.mul_smul] at hder
      exact smul_right_injective (SpinOp twoJ) (neg_ne_zero.mpr Complex.I_ne_zero) hder
    have hM_Jz : spinJz twoJ * M = M * spinJz twoJ := by
      simpa [spinDotJ_ez] using hM_comm_dotJ ezS2
    have hM_Jx : spinJx twoJ * M = M * spinJx twoJ := by
      have h := hM_comm_dotJ exS2
      simpa [spinDotJ, exS2, mkVec3] using h
    have hM_Jy : spinJy twoJ * M = M * spinJy twoJ := by
      have h := hM_comm_dotJ eyS2
      simpa [spinDotJ, eyS2, mkVec3] using h
    have hM_Jp : spinJp twoJ * M = M * spinJp twoJ := by
      have hjp : spinJp twoJ = spinJx twoJ + Complex.I • spinJy twoJ := by
        unfold spinJx spinJy; ext r c
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
        linear_combination -(1 / 2 : ℂ) * (spinJp twoJ r c - spinJm twoJ r c) * hI2
      rw [hjp, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, hM_Jx, hM_Jy]
    have hM_diag : ∀ r c : Fin (twoJ + 1), r ≠ c → M r c = 0 := by
      intro r c hrc
      have h := congr_fun (congr_fun hM_Jz r) c
      simp only [spinJz, Matrix.diagonal_mul, Matrix.mul_diagonal] at h
      have hne : ((spinM twoJ r : ℝ) : ℂ) - ((spinM twoJ c : ℝ) : ℂ) ≠ 0 := by
        intro heq; exact hrc (spinM_injective twoJ (Complex.ofReal_injective (sub_eq_zero.mp heq)))
      have h0 : (((spinM twoJ r : ℝ) : ℂ) - ((spinM twoJ c : ℝ) : ℂ)) * M r c = 0 := by
        linear_combination h
      exact (mul_eq_zero.mp h0).resolve_left hne
    have hM_const : ∀ k : Fin (twoJ + 1), M k k = M 0 0 := by
      intro k
      induction hk : k.val generalizing k with
      | zero => congr 1 <;> exact Fin.ext hk
      | succ m ih =>
        let k' : Fin (twoJ + 1) := ⟨m, by omega⟩
        have hcomm := congr_fun (congr_fun hM_Jp k) k'
        simp only [Matrix.mul_apply] at hcomm
        rw [Finset.sum_eq_single k', Finset.sum_eq_single k] at hcomm
        · have hjp_ne : spinJp twoJ k k' ≠ 0 := by
            unfold spinJp; simp only [Matrix.of_apply, hk, k', ↓reduceIte]
            exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by
              have h1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
              have h2 : (0 : ℝ) < (twoJ : ℝ) - (m : ℝ) := by
                have : (m : ℝ) < (twoJ : ℝ) := by exact_mod_cast (show m < twoJ by omega)
                linarith
              exact mul_pos h1 h2)).ne'
          have heq : M k k = M k' k' := mul_left_cancel₀ hjp_ne (by linear_combination -hcomm)
          exact heq.trans (ih k' rfl)
        · intro j _ hjk; rw [hM_diag k j (Ne.symm hjk), zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
        · intro j _ hjk'; rw [hM_diag j k' hjk', mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
    have hM_tr : M.trace = ((twoJ : ℂ) + 1) := by
      unfold Matrix.trace Matrix.diag
      rw [← hmu_sum _ _ (fun k _ ↦ continuous_generalSWKernel_entry twoJ ε k k)]
      have htr : (fun n : Sphere2 ↦ ∑ k : Fin (twoJ + 1), Δ n k k) = fun _ ↦ (1 : ℂ) := by
        funext n; exact htrace n
      rw [htr, hmu_const, mul_one]
    have hM00 : M 0 0 = 1 := by
      have htr2 : M.trace = ((twoJ : ℂ) + 1) * M 0 0 := by
        unfold Matrix.trace Matrix.diag
        simp_rw [hM_const]
        simp [Finset.sum_const, nsmul_eq_mul]
      rw [hM_tr] at htr2
      have hne : ((twoJ : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero twoJ)
      exact mul_left_cancel₀ hne (by linear_combination -htr2)
    intro r c
    change M r c = (1 : SpinOp twoJ) r c
    by_cases hrc : r = c
    · subst hrc; rw [hM_const r, hM00, Matrix.one_apply_eq]
    · rw [hM_diag r c hrc, Matrix.one_apply_ne hrc]
  have htracial : ∀ A B : SpinOp twoJ,
      sphereMuIntegralC twoJ (fun n ↦ wignerFn Δ A n * wignerFn Δ B n) = (A * B).trace := by
    let T : SpinOp twoJ → SpinOp twoJ := fun B r c ↦
      sphereMuIntegralC twoJ (fun n ↦ wignerFn Δ B n * Δ n r c)
    have hwig_cont : ∀ B : SpinOp twoJ, Continuous (wignerFn Δ B) := fun B ↦ by
      unfold wignerFn Matrix.trace Matrix.diag
      refine continuous_finset_sum _ fun r _ ↦ ?_
      simp only [Matrix.mul_apply]
      exact continuous_finset_sum _ fun k _ ↦
        continuous_const.mul (continuous_generalSWKernel_entry twoJ ε k r)
    have hT_add : ∀ B1 B2 : SpinOp twoJ, T (B1 + B2) = T B1 + T B2 := fun B1 B2 ↦ by
      ext r c; dsimp [T]
      have heq : (fun n ↦ wignerFn Δ (B1 + B2) n * Δ n r c) =
          fun n ↦ wignerFn Δ B1 n * Δ n r c + wignerFn Δ B2 n * Δ n r c := by
        funext n; unfold wignerFn; rw [add_mul, Matrix.trace_add, add_mul]
      rw [heq, hmu_add _ _ ((hwig_cont B1).mul (continuous_generalSWKernel_entry twoJ ε r c))
        ((hwig_cont B2).mul (continuous_generalSWKernel_entry twoJ ε r c))]
    have hT_smul : ∀ (c : ℂ) (B : SpinOp twoJ), T (c • B) = c • T B := fun c B ↦ by
      ext r k; dsimp [T]
      have heq : (fun n ↦ wignerFn Δ (c • B) n * Δ n r k) =
          fun n ↦ c * (wignerFn Δ B n * Δ n r k) := by
        funext n; unfold wignerFn; rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, mul_assoc]
      rw [heq, hmu_const_mul]; rfl
    have hT_conj : ∀ (a : Sphere2) (θ : ℝ) (B : SpinOp twoJ),
        T (spinRot twoJ a.1 θ * B * (spinRot twoJ a.1 θ)ᴴ) =
          spinRot twoJ a.1 θ * T B * (spinRot twoJ a.1 θ)ᴴ := by
      intro a θ B
      ext r c
      have h1 : (spinRot twoJ a.1 θ * T B * (spinRot twoJ a.1 θ)ᴴ) r c =
          sphereMuIntegralC twoJ (fun n ↦ wignerFn Δ B n *
            (spinRot twoJ a.1 θ * Δ n * (spinRot twoJ a.1 θ)ᴴ) r c) := by
        simp only [Matrix.mul_apply, Finset.sum_mul]
        rw [hmu_sum _ _ (fun k _ ↦ continuous_finset_sum _ fun l _ ↦
          (hwig_cont B).mul ((continuous_const.mul (continuous_generalSWKernel_entry twoJ ε l k)).mul continuous_const))]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hmu_sum _ _ (fun l _ ↦
          (hwig_cont B).mul ((continuous_const.mul (continuous_generalSWKernel_entry twoJ ε l k)).mul continuous_const))]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hpull : (fun n : Sphere2 ↦ wignerFn Δ B n * (spinRot twoJ a.1 θ r l * Δ n l k * (spinRot twoJ a.1 θ)ᴴ k c)) =
            fun n ↦ (spinRot twoJ a.1 θ r l * (spinRot twoJ a.1 θ)ᴴ k c) * (wignerFn Δ B n * Δ n l k) := by
          funext n; ring
        rw [hpull, hmu_const_mul]; dsimp [T]; ring
      rw [h1]
      have hwig_rot : ∀ n : Sphere2,
          wignerFn Δ (spinRot twoJ a.1 θ * B * (spinRot twoJ a.1 θ)ᴴ) (rodriguesS2 a θ n) = wignerFn Δ B n := by
        intro n
        unfold wignerFn
        rw [← hcov a θ n]
        have hprod : (spinRot twoJ a.1 θ * B * (spinRot twoJ a.1 θ)ᴴ) *
            (spinRot twoJ a.1 θ * Δ n * (spinRot twoJ a.1 θ)ᴴ) =
            spinRot twoJ a.1 θ * (B * Δ n) * (spinRot twoJ a.1 θ)ᴴ := by
          calc _ = spinRot twoJ a.1 θ * B * ((spinRot twoJ a.1 θ)ᴴ * spinRot twoJ a.1 θ) *
                Δ n * (spinRot twoJ a.1 θ)ᴴ := by noncomm_ring
            _ = spinRot twoJ a.1 θ * B * 1 * Δ n * (spinRot twoJ a.1 θ)ᴴ := by
                rw [spinRot_conjTranspose_mul_self]
            _ = _ := by noncomm_ring
        rw [hprod, Matrix.trace_mul_cycle, spinRot_conjTranspose_mul_self, one_mul]
      dsimp [T]
      rw [← sphereMuIntegralC_rodriguesS2 twoJ a θ
        ((hwig_cont _).mul (continuous_generalSWKernel_entry twoJ ε r c))]
      congr 1; funext n; rw [hwig_rot n, hcov a θ n]
    have hT_ad : ∀ (a : Sphere2) (B : SpinOp twoJ),
        T (adOp (spinDotJ twoJ a.1) B) = adOp (spinDotJ twoJ a.1) (T B) := by
      intro a B
      let Tlin : SpinOp twoJ →ₗ[ℂ] SpinOp twoJ :=
        { toFun := T, map_add' := hT_add, map_smul' := fun c X ↦ hT_smul c X }
      let Tclm : SpinOp twoJ →L[ℝ] SpinOp twoJ :=
        (Tlin.restrictScalars ℝ).toContinuousLinearMap
      have hrot_conj_deriv : ∀ X : SpinOp twoJ,
          HasDerivAt (fun θ : ℝ ↦ spinRot twoJ a.1 θ * X * (spinRot twoJ a.1 θ)ᴴ)
            ((-Complex.I) • adOp (spinDotJ twoJ a.1) X) 0 := by
        intro X
        have hdU := hasDerivAt_spinRot_zero twoJ a
        have hdUh : HasDerivAt (fun θ : ℝ ↦ (spinRot twoJ a.1 θ)ᴴ)
            (Complex.I • spinDotJ twoJ a.1) 0 := by
          have hneg : (fun θ : ℝ ↦ (spinRot twoJ a.1 θ)ᴴ) = fun θ ↦ spinRot twoJ a.1 (-θ) := by
            funext θ; exact (spinRot_neg_eq_conjTranspose twoJ a.1 θ).symm
          rw [hneg]
          have h := hdU.comp 0 (hasDerivAt_neg (0 : ℝ))
          convert h using 1
          simp [neg_zero, smul_neg, neg_neg]
        have h1 : HasDerivAt (fun θ : ℝ ↦ spinRot twoJ a.1 θ * X)
            (((-Complex.I) • spinDotJ twoJ a.1) * X) 0 := hdU.mul_const X
        have h2 := h1.mul hdUh
        convert h2 using 1
        rw [spinRot_zero, one_mul, Matrix.conjTranspose_one, mul_one, Matrix.smul_mul, Matrix.mul_smul]
        unfold adOp; ext r c; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
      have hlhs : HasDerivAt (fun θ : ℝ ↦ T (spinRot twoJ a.1 θ * B * (spinRot twoJ a.1 θ)ᴴ))
          (T ((-Complex.I) • adOp (spinDotJ twoJ a.1) B)) 0 :=
        Tclm.hasFDerivAt.comp_hasDerivAt 0 (hrot_conj_deriv B)
      have hrhs : HasDerivAt (fun θ : ℝ ↦ spinRot twoJ a.1 θ * T B * (spinRot twoJ a.1 θ)ᴴ)
          ((-Complex.I) • adOp (spinDotJ twoJ a.1) (T B)) 0 :=
        hrot_conj_deriv (T B)
      have heq_fn : (fun θ : ℝ ↦ T (spinRot twoJ a.1 θ * B * (spinRot twoJ a.1 θ)ᴴ)) =
          fun θ ↦ spinRot twoJ a.1 θ * T B * (spinRot twoJ a.1 θ)ᴴ :=
        funext fun θ ↦ hT_conj a θ B
      rw [heq_fn] at hlhs
      have hder := hlhs.unique hrhs
      rw [hT_smul] at hder
      exact smul_right_injective (SpinOp twoJ) (neg_ne_zero.mpr Complex.I_ne_zero) hder
    have hT_adJz : ∀ B, T (adOp (spinJz twoJ) B) = adOp (spinJz twoJ) (T B) := fun B ↦ by
      simpa [spinDotJ_ez] using hT_ad ezS2 B
    have hT_adJx : ∀ B, T (adOp (spinJx twoJ) B) = adOp (spinJx twoJ) (T B) := fun B ↦ by
      simpa [spinDotJ, exS2, mkVec3] using hT_ad exS2 B
    have hT_adJy : ∀ B, T (adOp (spinJy twoJ) B) = adOp (spinJy twoJ) (T B) := fun B ↦ by
      simpa [spinDotJ, eyS2, mkVec3] using hT_ad eyS2 B
    have hT_adJp : ∀ B, T (adOp (spinJp twoJ) B) = adOp (spinJp twoJ) (T B) := fun B ↦ by
      have hjp : spinJp twoJ = spinJx twoJ + Complex.I • spinJy twoJ := by
        unfold spinJx spinJy; ext r c
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
        linear_combination -(1 / 2 : ℂ) * (spinJp twoJ r c - spinJm twoJ r c) * hI2
      rw [hjp, adOp_add_left, adOp_smul_left, hT_add, hT_smul, hT_adJx, hT_adJy,
        adOp_add_left, adOp_smul_left]
    have hT_adJm : ∀ B, T (adOp (spinJm twoJ) B) = adOp (spinJm twoJ) (T B) := fun B ↦ by
      have hjm : spinJm twoJ = spinJx twoJ - Complex.I • spinJy twoJ := by
        unfold spinJx spinJy; ext r c
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
        linear_combination (1 / 2 : ℂ) * (spinJp twoJ r c - spinJm twoJ r c) * hI2
      rw [hjm, sub_eq_add_neg, ← neg_smul, adOp_add_left, adOp_smul_left, hT_add, hT_smul,
        hT_adJx, hT_adJy, adOp_add_left, adOp_smul_left]
    have hT_adCas : ∀ B, T (adCasimir B) = adCasimir (T B) := fun B ↦ by
      unfold adCasimir; rw [hT_add, hT_add, hT_adJx, hT_adJx, hT_adJy, hT_adJy, hT_adJz, hT_adJz]
    have hT_onb : ∀ p : TensorIdx twoJ, T (tensorONB twoJ p) = tensorONB twoJ p := by
      have hT_ql : ∀ l : Fin (twoJ + 1), ∃ α : ℂ,
          T (evalRealPolyOp (discPoly twoJ l) (spinJz twoJ)) =
            α • evalRealPolyOp (discPoly twoJ l) (spinJz twoJ) := by
        intro l
        set Ql := evalRealPolyOp (discPoly twoJ l) (spinJz twoJ)
        have hJz0 : adOp (spinJz twoJ) (T Ql) = 0 := by
          rw [← hT_adJz]
          have h0 : adOp (spinJz twoJ) Ql = 0 := by simpa using adJz_iter_Jp twoJ l 0
          rw [h0]; have := hT_smul 0 Ql; simpa using this
        have hCas : adCasimir (T Ql) = (((l.val : ℝ) * ((l.val : ℝ) + 1) : ℝ) : ℂ) • T Ql := by
          rw [← hT_adCas, adCasimir_discPoly_Jz, hT_smul]
        let pl : TensorIdx twoJ := ⟨l, ⟨l.val, by omega⟩⟩
        have hpl_raw : tensorRaw twoJ pl.1 pl.2 = Ql := by
          simp [pl, tensorRaw, Ql]
        have hpl_onb : tensorONB twoJ pl = Ql := by
          unfold tensorONB
          rw [hpl_raw]
          have h1 : (Qlᴴ * Ql).trace = (1 : ℝ) := by
            rw [(evalRealPolyOp_isHermitian _ (spinJz_isHermitian twoJ)).eq,
              evalRealPolyOp_diagonal, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
            have h := discPoly_orthonormal twoJ l l
            rw [if_pos rfl] at h; unfold discIP at h; exact_mod_cast h
          rw [h1, Complex.ofReal_re, Real.sqrt_one, div_one, Complex.ofReal_one, one_smul]
        refine ⟨((tensorONB twoJ pl)ᴴ * T Ql).trace, ?_⟩
        conv_lhs => rw [tensorONB_expand twoJ (T Ql)]
        rw [Finset.sum_eq_single pl]
        · rw [hpl_onb]
        · intro q _ hqpl
          have hzero : ((tensorONB twoJ q)ᴴ * T Ql).trace = 0 := by
            by_cases hql : q.1 = l
            · have hsym : ((adOp (spinJz twoJ) (tensorRaw twoJ q.1 q.2))ᴴ * T Ql).trace =
                  ((tensorRaw twoJ q.1 q.2)ᴴ * adOp (spinJz twoJ) (T Ql)).trace := by
                have h := trace_conjTranspose_adOp (spinJz twoJ) (tensorRaw twoJ q.1 q.2) (T Ql)
                rw [(spinJz_isHermitian twoJ).eq] at h; exact h
              rw [adJz_tensorRaw, hJz0, Matrix.mul_zero, Matrix.trace_zero,
                Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] at hsym
              simp only [Complex.star_def, map_intCast] at hsym
              have hne : (((q.2.val : ℤ) - (q.1.val : ℤ) : ℤ) : ℂ) ≠ 0 := by
                intro heq
                have hint : (q.2.val : ℤ) - (q.1.val : ℤ) = 0 := Int.cast_injective heq
                apply hqpl; rcases q with ⟨lq, kq⟩; dsimp [pl] at hql hint ⊢; subst hql
                congr 1; ext; omega
              have hr0 := (mul_eq_zero.mp hsym).resolve_left hne
              unfold tensorONB; rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul,
                smul_eq_mul, hr0, mul_zero]
            · have hsym := trace_conjTranspose_adCasimir (tensorRaw twoJ q.1 q.2) (T Ql)
              rw [adCasimir_tensorRaw, hCas, Matrix.conjTranspose_smul, Matrix.smul_mul,
                Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul] at hsym
              simp only [Complex.star_def, Complex.conj_ofReal] at hsym
              have hne : (((q.1.val : ℝ) * ((q.1.val : ℝ) + 1) : ℝ) : ℂ) ≠
                  (((l.val : ℝ) * ((l.val : ℝ) + 1) : ℝ) : ℂ) := by
                intro heq
                have hr : (q.1.val : ℝ) * ((q.1.val : ℝ) + 1) = (l.val : ℝ) * ((l.val : ℝ) + 1) :=
                  Complex.ofReal_injective heq
                have h1 : (0 : ℝ) ≤ (q.1.val : ℝ) := Nat.cast_nonneg _
                have h2 : (0 : ℝ) ≤ (l.val : ℝ) := Nat.cast_nonneg _
                exact hql (Fin.ext (Nat.cast_injective (show (q.1.val : ℝ) = (l.val : ℝ) by nlinarith)))
              have hr0 := (mul_eq_zero.mp (show (_ - _) * ((tensorRaw twoJ q.1 q.2)ᴴ * T Ql).trace = 0 by
                linear_combination hsym)).resolve_left (sub_ne_zero.mpr hne)
              unfold tensorONB; rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul,
                smul_eq_mul, hr0, mul_zero]
          rw [hzero, zero_smul]
        · intro h; exact absurd (Finset.mem_univ _) h
      intro ⟨l, k⟩
      obtain ⟨α, hα⟩ := hT_ql l
      have hT_raw : ∀ k' : Fin (2 * l.val + 1), T (tensorRaw twoJ l k') = α • tensorRaw twoJ l k' := by
        intro k'
        have hJp : ∀ a : ℕ, T ((adOp (spinJp twoJ))^[a] (evalRealPolyOp (discPoly twoJ l) (spinJz twoJ))) =
            α • (adOp (spinJp twoJ))^[a] (evalRealPolyOp (discPoly twoJ l) (spinJz twoJ)) := by
          intro a; induction a with
          | zero => exact hα
          | succ m ih => rw [Function.iterate_succ_apply', hT_adJp, ih, adOp_smul]
        have hJm : ∀ a : ℕ, T ((adOp (spinJm twoJ))^[a] (evalRealPolyOp (discPoly twoJ l) (spinJz twoJ))) =
            α • (adOp (spinJm twoJ))^[a] (evalRealPolyOp (discPoly twoJ l) (spinJz twoJ)) := by
          intro a; induction a with
          | zero => exact hα
          | succ m ih => rw [Function.iterate_succ_apply', hT_adJm, ih, adOp_smul]
        unfold tensorRaw; split_ifs
        · exact hJp _
        · exact hJm _
      have hT_k : ∀ k' : Fin (2 * l.val + 1), T (tensorONB twoJ ⟨l, k'⟩) = α • tensorONB twoJ ⟨l, k'⟩ := by
        intro k'; unfold tensorONB; rw [hT_smul, hT_raw k', smul_comm]
      have hsum_lhs : ∑ k' : Fin (2 * l.val + 1), ((tensorONB twoJ ⟨l, k'⟩)ᴴ * T (tensorONB twoJ ⟨l, k'⟩)).trace =
          ((2 * l.val + 1 : ℕ) : ℂ) * α := by
        have hterm : ∀ k' : Fin (2 * l.val + 1),
            ((tensorONB twoJ ⟨l, k'⟩)ᴴ * T (tensorONB twoJ ⟨l, k'⟩)).trace = α := fun k' ↦ by
          rw [hT_k k', Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, tensorONB_orthonormal, if_pos rfl, mul_one]
        simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hsum_rhs : ∑ k' : Fin (2 * l.val + 1), ((tensorONB twoJ ⟨l, k'⟩)ᴴ * T (tensorONB twoJ ⟨l, k'⟩)).trace =
          ((2 * l.val + 1 : ℕ) : ℂ) := by
        have hterm : ∀ k' : Fin (2 * l.val + 1),
            ((tensorONB twoJ ⟨l, k'⟩)ᴴ * T (tensorONB twoJ ⟨l, k'⟩)).trace =
            sphereMuIntegralC twoJ (fun n ↦
              ((tensorONB twoJ ⟨l, k'⟩)ᴴ * Δ n).trace * ((Δ n)ᴴ * tensorONB twoJ ⟨l, k'⟩).trace) := by
          intro k'
          unfold Matrix.trace Matrix.diag
          simp only [Matrix.mul_apply]
          rw [hmu_sum _ _ (fun r _ ↦ continuous_finset_sum _ fun c _ ↦
            continuous_const.mul ((hwig_cont _).mul (continuous_generalSWKernel_entry twoJ ε c r)))]
          have hEq : (fun n : Sphere2 ↦ ∑ r : Fin (twoJ + 1), ∑ c : Fin (twoJ + 1),
                (tensorONB twoJ ⟨l, k'⟩)ᴴ r c * (wignerFn Δ (tensorONB twoJ ⟨l, k'⟩) n * Δ n c r)) =
              fun n ↦ ((tensorONB twoJ ⟨l, k'⟩)ᴴ * Δ n).trace * ((Δ n)ᴴ * tensorONB twoJ ⟨l, k'⟩).trace := by
            funext n
            rw [(hherm n).eq, Matrix.trace_mul_comm (Δ n)]
            unfold wignerFn Matrix.trace Matrix.diag
            simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun r' _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun c' _ ↦ by ring
          rw [← hEq]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [hmu_sum _ _ (fun c _ ↦ continuous_const.mul ((hwig_cont _).mul (continuous_generalSWKernel_entry twoJ ε c r)))]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [hmu_const_mul]; rfl
        simp_rw [hterm]
        rw [← hmu_sum _ _ (fun k' _ ↦
          ((continuous_finset_sum _ fun r _ ↦ continuous_finset_sum _ fun c _ ↦
            continuous_const.mul (continuous_generalSWKernel_entry twoJ ε c r)).mul
          (continuous_finset_sum _ fun r _ ↦ continuous_finset_sum _ fun c _ ↦
            (continuous_generalSWKernel_entry twoJ ε c r).star.mul continuous_const)))]
        have hconst_n : ∀ n : Sphere2,
            ∑ k' : Fin (2 * l.val + 1),
              ((tensorONB twoJ ⟨l, k'⟩)ᴴ * Δ n).trace * ((Δ n)ᴴ * tensorONB twoJ ⟨l, k'⟩).trace =
            (((2 * (l.val : ℝ) + 1) / ((twoJ : ℝ) + 1) : ℝ) : ℂ) := by
          intro n
          let Pl : SpinOp twoJ → SpinOp twoJ := fun X ↦
            ∑ k' : Fin (2 * l.val + 1), ((tensorONB twoJ ⟨l, k'⟩)ᴴ * X).trace • tensorONB twoJ ⟨l, k'⟩
          have hPl_norm : ∀ X : SpinOp twoJ,
              ((Pl X)ᴴ * Pl X).trace =
                ∑ k' : Fin (2 * l.val + 1), ((tensorONB twoJ ⟨l, k'⟩)ᴴ * X).trace * (Xᴴ * tensorONB twoJ ⟨l, k'⟩).trace := by
            intro X
            dsimp [Pl]
            rw [Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.trace_sum]
            refine Finset.sum_congr rfl fun k' _ ↦ ?_
            rw [Matrix.mul_sum, Matrix.trace_sum, Finset.sum_eq_single k']
            · rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
                Matrix.trace_smul, smul_eq_mul, smul_eq_mul, tensorONB_orthonormal, if_pos rfl, mul_one]
              have hstar : star ((tensorONB twoJ ⟨l, k'⟩)ᴴ * X).trace = (Xᴴ * tensorONB twoJ ⟨l, k'⟩).trace := by
                rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
              rw [hstar, mul_comm]
            · intro k'' _ hne
              rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
                Matrix.trace_smul, smul_eq_mul, smul_eq_mul, tensorONB_orthonormal,
                if_neg (fun h ↦ hne (Sigma.mk.inj_iff.mp h |>.2 |> eq_of_heq).symm), mul_zero, mul_zero]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hPl_conj : ∀ (a : Sphere2) (θ : ℝ) (X : SpinOp twoJ),
              Pl (spinRot twoJ a.1 θ * X * (spinRot twoJ a.1 θ)ᴴ) =
                spinRot twoJ a.1 θ * Pl X * (spinRot twoJ a.1 θ)ᴴ := by
            intro a θ X
            set U := spinRot twoJ a.1 θ
            have hdecomp : ∀ Y : SpinOp twoJ,
                Y = Pl Y + ∑ l' : Fin (twoJ + 1), if l' = l then 0 else
                  ∑ k' : Fin (2 * l'.val + 1), ((tensorONB twoJ ⟨l', k'⟩)ᴴ * Y).trace • tensorONB twoJ ⟨l', k'⟩ := by
              intro Y
              conv_lhs => rw [tensorONB_expand twoJ Y]
              rw [Fintype.sum_sigma]
              have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin (twoJ + 1)))
                (fun l' ↦ ∑ k' : Fin (2 * l'.val + 1), ((tensorONB twoJ ⟨l', k'⟩)ᴴ * Y).trace • tensorONB twoJ ⟨l', k'⟩)
                (Finset.mem_univ l)
              rw [← hsplit]; congr 1
              rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
              refine Finset.sum_congr ?_ fun _ _ ↦ rfl
              ext l'; simp [Finset.mem_erase, Finset.mem_filter]
            have hcas_Pl : adCasimir (U * Pl X * Uᴴ) =
                (((l.val : ℝ) * ((l.val : ℝ) + 1) : ℝ) : ℂ) • (U * Pl X * Uᴴ) := by
              rw [adCasimir_conj]
              have h1 : adCasimir (Pl X) = (((l.val : ℝ) * ((l.val : ℝ) + 1) : ℝ) : ℂ) • Pl X := by
                dsimp [Pl]
                have hsum_cas : ∀ {ι : Type*} (s : Finset ι) (f : ι → SpinOp twoJ),
                    adCasimir (∑ i ∈ s, f i) = ∑ i ∈ s, adCasimir (f i) := by
                  intro ι s f; classical induction s using Finset.induction_on with
                  | empty => simp [adCasimir_zero]
                  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, adCasimir_add, ih]
                rw [hsum_cas, Finset.smul_sum]
                refine Finset.sum_congr rfl fun k' _ ↦ ?_
                rw [adCasimir_smul, show adCasimir (tensorONB twoJ ⟨l, k'⟩) =
                    (((l.val : ℝ) * ((l.val : ℝ) + 1) : ℝ) : ℂ) • tensorONB twoJ ⟨l, k'⟩ by
                  unfold tensorONB; rw [adCasimir_smul, adCasimir_tensorRaw, smul_comm], smul_comm]
              rw [h1, Matrix.mul_smul, Matrix.smul_mul]
            have horth_diff : ∀ k' : Fin (2 * l.val + 1),
                ((tensorONB twoJ ⟨l, k'⟩)ᴴ * (U * (X - Pl X) * Uᴴ)).trace = 0 := by
              intro k'
              have hX_sub : X - Pl X = ∑ l' : Fin (twoJ + 1), if l' = l then 0 else
                  ∑ k'' : Fin (2 * l'.val + 1), ((tensorONB twoJ ⟨l', k''⟩)ᴴ * X).trace • tensorONB twoJ ⟨l', k''⟩ :=
                eq_sub_of_add_eq' (hdecomp X).symm
              rw [hX_sub, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum]
              refine Finset.sum_eq_zero fun l' _ ↦ ?_
              split_ifs with hl'
              · simp
              · rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum]
                refine Finset.sum_eq_zero fun k'' _ ↦ ?_
                rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
                have hsym := trace_conjTranspose_adCasimir (tensorRaw twoJ l k') (U * tensorRaw twoJ l' k'' * Uᴴ)
                rw [adCasimir_tensorRaw, adCasimir_conj, adCasimir_tensorRaw, Matrix.mul_smul, Matrix.smul_mul,
                  Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
                  Matrix.trace_smul, smul_eq_mul, smul_eq_mul] at hsym
                simp only [Complex.star_def, Complex.conj_ofReal] at hsym
                have hne : (((l.val : ℝ) * ((l.val : ℝ) + 1) : ℝ) : ℂ) ≠
                    (((l'.val : ℝ) * ((l'.val : ℝ) + 1) : ℝ) : ℂ) := by
                  intro heq
                  have hr : (l.val : ℝ) * ((l.val : ℝ) + 1) = (l'.val : ℝ) * ((l'.val : ℝ) + 1) :=
                    Complex.ofReal_injective heq
                  have h1 : (0 : ℝ) ≤ (l.val : ℝ) := Nat.cast_nonneg _
                  have h2 : (0 : ℝ) ≤ (l'.val : ℝ) := Nat.cast_nonneg _
                  exact hl' (Fin.ext (Nat.cast_injective (show (l'.val : ℝ) = (l.val : ℝ) by nlinarith)))
                have hr0 := (mul_eq_zero.mp (show (_ - _) * ((tensorRaw twoJ l k')ᴴ * (U * tensorRaw twoJ l' k'' * Uᴴ)).trace = 0 by
                  linear_combination hsym)).resolve_left (sub_ne_zero.mpr hne)
                unfold tensorONB
                rw [Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
                  Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
                  hr0, mul_zero, mul_zero, mul_zero]
            have hUX : U * X * Uᴴ = U * Pl X * Uᴴ + U * (X - Pl X) * Uᴴ := by noncomm_ring
            have hUPl_eq : Pl (U * Pl X * Uᴴ) = U * Pl X * Uᴴ := by
              conv_rhs => rw [tensorONB_expand twoJ (U * Pl X * Uᴴ)]
              rw [Fintype.sum_sigma, Finset.sum_eq_single l]
              · rfl
              · intro l' _ hl'
                refine Finset.sum_eq_zero fun k'' _ ↦ ?_
                have hsym := trace_conjTranspose_adCasimir (tensorRaw twoJ l' k'') (U * Pl X * Uᴴ)
                rw [adCasimir_tensorRaw, hcas_Pl, Matrix.conjTranspose_smul, Matrix.smul_mul,
                  Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul] at hsym
                simp only [Complex.star_def, Complex.conj_ofReal] at hsym
                have hne : (((l'.val : ℝ) * ((l'.val : ℝ) + 1) : ℝ) : ℂ) ≠
                    (((l.val : ℝ) * ((l.val : ℝ) + 1) : ℝ) : ℂ) := by
                  intro heq
                  have hr : (l'.val : ℝ) * ((l'.val : ℝ) + 1) = (l.val : ℝ) * ((l.val : ℝ) + 1) :=
                    Complex.ofReal_injective heq
                  have h1 : (0 : ℝ) ≤ (l'.val : ℝ) := Nat.cast_nonneg _
                  have h2 : (0 : ℝ) ≤ (l.val : ℝ) := Nat.cast_nonneg _
                  exact hl' (Fin.ext (Nat.cast_injective (show (l'.val : ℝ) = (l.val : ℝ) by nlinarith)))
                have hr0 := (mul_eq_zero.mp (show (_ - _) * ((tensorRaw twoJ l' k'')ᴴ * (U * Pl X * Uᴴ)).trace = 0 by
                  linear_combination hsym)).resolve_left (sub_ne_zero.mpr hne)
                unfold tensorONB
                rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
                  hr0, mul_zero, zero_smul]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [hUX]
            have hPl_add : Pl (U * Pl X * Uᴴ + U * (X - Pl X) * Uᴴ) =
                Pl (U * Pl X * Uᴴ) + Pl (U * (X - Pl X) * Uᴴ) := by
              dsimp [Pl]; rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun k' _ ↦ by rw [Matrix.mul_add, Matrix.trace_add, add_smul]
            rw [hPl_add, hUPl_eq]
            have hPl_zero : Pl (U * (X - Pl X) * Uᴴ) = 0 := by
              dsimp [Pl]; refine Finset.sum_eq_zero fun k' _ ↦ by rw [horth_diff k', zero_smul]
            rw [hPl_zero, add_zero]
          obtain ⟨a, θ, haθ⟩ := exists_rodrigues_ez_eq n
          have hro : rodriguesS2 a θ ezS2 = n := Subtype.ext haθ
          rw [← hPl_norm (Δ n), ← hro, ← hcov a θ ezS2, hPl_conj a θ (Δ ezS2)]
          have hinv : ((spinRot twoJ a.1 θ * Pl (Δ ezS2) * (spinRot twoJ a.1 θ)ᴴ)ᴴ *
              (spinRot twoJ a.1 θ * Pl (Δ ezS2) * (spinRot twoJ a.1 θ)ᴴ)).trace =
              ((Pl (Δ ezS2))ᴴ * Pl (Δ ezS2)).trace := by
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
            have hprod : spinRot twoJ a.1 θ * (Pl (Δ ezS2))ᴴ * (spinRot twoJ a.1 θ)ᴴ *
                (spinRot twoJ a.1 θ * Pl (Δ ezS2) * (spinRot twoJ a.1 θ)ᴴ) =
                spinRot twoJ a.1 θ * ((Pl (Δ ezS2))ᴴ * Pl (Δ ezS2)) * (spinRot twoJ a.1 θ)ᴴ := by
              calc _ = spinRot twoJ a.1 θ * (Pl (Δ ezS2))ᴴ *
                    ((spinRot twoJ a.1 θ)ᴴ * spinRot twoJ a.1 θ) * Pl (Δ ezS2) * (spinRot twoJ a.1 θ)ᴴ := by noncomm_ring
                _ = spinRot twoJ a.1 θ * (Pl (Δ ezS2))ᴴ * 1 * Pl (Δ ezS2) * (spinRot twoJ a.1 θ)ᴴ := by
                    rw [spinRot_conjTranspose_mul_self]
                _ = _ := by noncomm_ring
            rw [hprod, Matrix.trace_mul_cycle, spinRot_conjTranspose_mul_self, one_mul]
          rw [hinv, hPl_norm (Δ ezS2)]
          let kl : Fin (2 * l.val + 1) := ⟨l.val, by omega⟩
          have hkl_onb : tensorONB twoJ ⟨l, kl⟩ = evalRealPolyOp (discPoly twoJ l) (spinJz twoJ) := by
            unfold tensorONB
            have hraw : tensorRaw twoJ l kl = evalRealPolyOp (discPoly twoJ l) (spinJz twoJ) := by
              simp [kl, tensorRaw]
            rw [hraw]
            have h1 : ((evalRealPolyOp (discPoly twoJ l) (spinJz twoJ))ᴴ *
                evalRealPolyOp (discPoly twoJ l) (spinJz twoJ)).trace = (1 : ℝ) := by
              rw [(evalRealPolyOp_isHermitian _ (spinJz_isHermitian twoJ)).eq,
                evalRealPolyOp_diagonal, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
              have h := discPoly_orthonormal twoJ l l
              rw [if_pos rfl] at h; unfold discIP at h; exact_mod_cast h
            rw [h1, Complex.ofReal_re, Real.sqrt_one, div_one, Complex.ofReal_one, one_smul]
          have hΔ_ez_expand : ∀ k' : Fin (2 * l.val + 1),
              ((tensorONB twoJ ⟨l, k'⟩)ᴴ * Δ ezS2).trace =
                if k' = kl then (((ε.1 l : ℝ) * Real.sqrt ((2 * (l.val : ℝ) + 1) / ((twoJ : ℝ) + 1)) : ℝ) : ℂ)
                else 0 := by
            intro k'
            dsimp [Δ, generalSWKernel]
            rw [spinDotJ_ez, Matrix.mul_sum, Matrix.trace_sum]
            rw [Finset.sum_eq_single l]
            · rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← hkl_onb, tensorONB_orthonormal]
              by_cases hk' : k' = kl
              · subst hk'; simp
              · rw [if_neg hk', if_neg (fun h ↦ hk' (eq_of_heq (Sigma.mk.inj_iff.mp h).2)), mul_zero]
            · intro l' _ hll'
              rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
              let kl' : Fin (2 * l'.val + 1) := ⟨l'.val, by omega⟩
              have hkl'_onb : tensorONB twoJ ⟨l', kl'⟩ = evalRealPolyOp (discPoly twoJ l') (spinJz twoJ) := by
                unfold tensorONB
                have hraw : tensorRaw twoJ l' kl' = evalRealPolyOp (discPoly twoJ l') (spinJz twoJ) := by
                  simp [kl', tensorRaw]
                rw [hraw]
                have h1 : ((evalRealPolyOp (discPoly twoJ l') (spinJz twoJ))ᴴ *
                    evalRealPolyOp (discPoly twoJ l') (spinJz twoJ)).trace = (1 : ℝ) := by
                  rw [(evalRealPolyOp_isHermitian _ (spinJz_isHermitian twoJ)).eq,
                    evalRealPolyOp_diagonal, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
                  have h := discPoly_orthonormal twoJ l' l'
                  rw [if_pos rfl] at h; unfold discIP at h; exact_mod_cast h
                rw [h1, Complex.ofReal_re, Real.sqrt_one, div_one, Complex.ofReal_one, one_smul]
              rw [← hkl'_onb, tensorONB_orthonormal, if_neg (fun h ↦ hll' (Sigma.mk.inj_iff.mp h).1.symm), mul_zero]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [Finset.sum_eq_single kl]
          · have h1 := hΔ_ez_expand kl
            rw [if_pos rfl] at h1
            have h2 : ((Δ ezS2)ᴴ * tensorONB twoJ ⟨l, kl⟩).trace =
                star (((tensorONB twoJ ⟨l, kl⟩)ᴴ * Δ ezS2).trace) := by
              rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
            rw [h2, h1, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
            congr 1
            have hεsq : (ε.1 l) ^ 2 = 1 := by rcases ε.2.2 l with h | h <;> rw [h] <;> norm_num
            have hsq := Real.mul_self_sqrt (by positivity : 0 ≤ (2 * (l.val : ℝ) + 1) / ((twoJ : ℝ) + 1))
            calc (ε.1 l * Real.sqrt ((2 * (l.val : ℝ) + 1) / ((twoJ : ℝ) + 1))) *
                  (ε.1 l * Real.sqrt ((2 * (l.val : ℝ) + 1) / ((twoJ : ℝ) + 1)))
                = (ε.1 l) ^ 2 * (Real.sqrt ((2 * (l.val : ℝ) + 1) / ((twoJ : ℝ) + 1)) *
                    Real.sqrt ((2 * (l.val : ℝ) + 1) / ((twoJ : ℝ) + 1))) := by ring
              _ = (2 * (l.val : ℝ) + 1) / ((twoJ : ℝ) + 1) := by rw [hεsq, hsq, one_mul]
          · intro k' _ hk'
            rw [hΔ_ez_expand k', if_neg hk', zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hconst_n]
        rw [hmu_const]
        have hne : ((twoJ : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero twoJ)
        push_cast; field_simp [hne]
      have hα1 : α = 1 := by
        have hne : ((2 * l.val + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (2 * l.val))
        exact mul_left_cancel₀ hne (by rw [← hsum_lhs, hsum_rhs, mul_one])
      rw [hT_k k, hα1, one_smul]
    have hT_id : ∀ B : SpinOp twoJ, T B = B := by
      intro B
      conv_lhs => rw [tensorONB_expand twoJ B]
      have hT_sum : ∀ {ι : Type*} (s : Finset ι) (f : ι → SpinOp twoJ),
          T (∑ i ∈ s, f i) = ∑ i ∈ s, T (f i) := by
        intro ι s f; classical induction s using Finset.induction_on with
        | empty =>
          have := hT_smul 0 (0 : SpinOp twoJ); simpa using this
        | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, hT_add, ih]
      rw [hT_sum]
      conv_rhs => rw [tensorONB_expand twoJ B]
      refine Finset.sum_congr rfl fun p _ ↦ by rw [hT_smul, hT_onb p]
    intro A B
    have hEq : (A * T B).trace = sphereMuIntegralC twoJ (fun n ↦ wignerFn Δ A n * wignerFn Δ B n) := by
      unfold Matrix.trace Matrix.diag
      simp only [Matrix.mul_apply]
      rw [hmu_sum _ _ (fun r _ ↦ continuous_finset_sum _ fun c _ ↦
        continuous_const.mul ((hwig_cont B).mul (continuous_generalSWKernel_entry twoJ ε c r)))]
      have hfn : (fun n : Sphere2 ↦ ∑ r : Fin (twoJ + 1), ∑ c : Fin (twoJ + 1),
            A r c * (wignerFn Δ B n * Δ n c r)) =
          fun n ↦ wignerFn Δ A n * wignerFn Δ B n := by
        funext n; unfold wignerFn Matrix.trace Matrix.diag
        simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
      rw [← hfn]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [hmu_sum _ _ (fun c _ ↦ continuous_const.mul ((hwig_cont B).mul (continuous_generalSWKernel_entry twoJ ε c r)))]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [hmu_const_mul]; rfl
    rw [← hEq, hT_id B]
  have hpoly : ∀ A : SpinOp twoJ, IsSphericalPoly twoJ (wignerFn Δ A) := by
    intro A
    choose Qrc hQrc_deg hQrc_eq using fun (r c : Fin (twoJ + 1)) ↦
      isSphericalPoly_generalSWKernel_entry twoJ ε r c
    refine ⟨∑ r : Fin (twoJ + 1), ∑ c : Fin (twoJ + 1), MvPolynomial.C (A r c) * Qrc c r, ?_, fun n ↦ ?_⟩
    · refine (MvPolynomial.totalDegree_finset_sum _ _).trans (Finset.sup_le fun r _ ↦ ?_)
      refine (MvPolynomial.totalDegree_finset_sum _ _).trans (Finset.sup_le fun c _ ↦ ?_)
      calc _ ≤ 0 + twoJ := Nat.add_le_add (by simp) (hQrc_deg c r)
        _ = twoJ := zero_add _
    · unfold wignerFn Matrix.trace Matrix.diag
      simp only [Matrix.mul_apply, map_sum, map_mul, MvPolynomial.eval_C]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
      rw [← hQrc_eq c r n]
  exact ⟨hherm, htrace, hres, hcov, htracial, hsq, hpoly⟩

end Hudson
