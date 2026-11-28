/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import ChallengeDefs
import Hudson.Basic
import Hudson.PiRotation
import Hudson.SphereIntegral
import Hudson.Legendre

/-!
# Spherical Nikolskii Inequality (Lemma 5.2, Section 5.1)

Combines `SO(3)`-invariance of `sphereNormIntegral`, azimuthal averaging to a univariate
polynomial of degree `≤ M`, and the 1D Legendre Nikolskii bound `poly_nikolskii_one` to
prove `lemma_5_2_spherical_nikolskii_inequality`.
-/

open scoped BigOperators Polynomial Matrix
open Polynomial

namespace Hudson

lemma continuous_eval_sphere2 (Q : MvPolynomial (Fin 3) ℂ) :
    Continuous (fun n : Sphere2 ↦ MvPolynomial.eval (fun i ↦ (n.1 i : ℂ)) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.eval_C]; exact continuous_const
  | add p1 p2 ih1 ih2 =>
    simp only [map_add]; exact ih1.add ih2
  | mul_X p1 k ih1 =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact ih1.mul (Complex.continuous_ofReal.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp continuous_subtype_val))

lemma eval_bind₁_fin3 (L : Fin 3 → MvPolynomial (Fin 3) ℂ) (v : Fin 3 → ℂ)
    (Q : MvPolynomial (Fin 3) ℂ) :
    MvPolynomial.eval v (MvPolynomial.bind₁ L Q) =
      MvPolynomial.eval (fun i ↦ MvPolynomial.eval v (L i)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp
  | add p q ihp ihq => simp only [map_add, ihp, ihq]
  | mul_X p k ihp => simp only [map_mul, MvPolynomial.bind₁_X_right, MvPolynomial.eval_X, ihp]

lemma aeval_monomial_fin3 (L : Fin 3 → MvPolynomial (Fin 3) ℂ) (d : Fin 3 →₀ ℕ) (c : ℂ) :
    MvPolynomial.aeval L (MvPolynomial.monomial d c) =
      MvPolynomial.C c * (L 0 ^ d 0 * L 1 ^ d 1 * L 2 ^ d 2) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_monomial,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
  simp [Algebra.algebraMap_eq_smul_one, MvPolynomial.C_eq_smul_one, mul_assoc]

lemma totalDegree_linear_form_le (c0 c1 c2 : ℂ) :
    (MvPolynomial.C c0 * MvPolynomial.X (0 : Fin 3) +
     MvPolynomial.C c1 * MvPolynomial.X (1 : Fin 3) +
     MvPolynomial.C c2 * MvPolynomial.X (2 : Fin 3)).totalDegree ≤ 1 := by
  have h0 : (MvPolynomial.C c0 * MvPolynomial.X (0 : Fin 3)).totalDegree ≤ 1 := by
    calc _ ≤ (MvPolynomial.C c0 : MvPolynomial (Fin 3) ℂ).totalDegree +
            (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) ℂ).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ ≤ 0 + 1 := by simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
      _ = 1 := zero_add 1
  have h1 : (MvPolynomial.C c1 * MvPolynomial.X (1 : Fin 3)).totalDegree ≤ 1 := by
    calc _ ≤ (MvPolynomial.C c1 : MvPolynomial (Fin 3) ℂ).totalDegree +
            (MvPolynomial.X (1 : Fin 3) : MvPolynomial (Fin 3) ℂ).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ ≤ 0 + 1 := by simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
      _ = 1 := zero_add 1
  have h2 : (MvPolynomial.C c2 * MvPolynomial.X (2 : Fin 3)).totalDegree ≤ 1 := by
    calc _ ≤ (MvPolynomial.C c2 : MvPolynomial (Fin 3) ℂ).totalDegree +
            (MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) ℂ).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ ≤ 0 + 1 := by simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
      _ = 1 := zero_add 1
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le ((MvPolynomial.totalDegree_add _ _).trans (max_le h0 h1)) h2)

lemma isSphericalPoly_comp_rodriguesS2 {M : ℕ} {P : Sphere2 → ℂ} (hP : IsSphericalPoly M P)
    (a : Sphere2) (θ : ℝ) :
    IsSphericalPoly M (fun n ↦ P (rodriguesS2 a θ n)) := by
  obtain ⟨Q, hQdeg, hQ⟩ := hP
  let R : Matrix (Fin 3) (Fin 3) ℝ := LinearMap.toMatrix' (rodriguesPiCLM a θ).toLinearMap
  let L : Fin 3 → MvPolynomial (Fin 3) ℂ := fun i ↦
    MvPolynomial.C (R i 0 : ℂ) * MvPolynomial.X 0 +
    MvPolynomial.C (R i 1 : ℂ) * MvPolynomial.X 1 +
    MvPolynomial.C (R i 2 : ℂ) * MvPolynomial.X 2
  have hL_deg : ∀ i : Fin 3, (L i).totalDegree ≤ 1 := fun i ↦ totalDegree_linear_form_le _ _ _
  have hL_eval : ∀ (n : Sphere2) (i : Fin 3),
      MvPolynomial.eval (fun k ↦ (n.1 k : ℂ)) (L i) = ((rodriguesS2 a θ n).1 i : ℂ) := by
    intro n i
    have hmul : Matrix.mulVec R n.1.ofLp i = (rodriguesPiCLM a θ n.1.ofLp) i := by
      have h := Matrix.toLin'_toMatrix' (rodriguesPiCLM a θ).toLinearMap
      have hv := congr_fun (LinearMap.congr_fun h n.1.ofLp) i
      simpa [R, Matrix.toLin'_apply] using hv
    have hdot : Matrix.mulVec R n.1.ofLp i = R i 0 * n.1 0 + R i 1 * n.1 1 + R i 2 * n.1 2 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hEq : R i 0 * n.1 0 + R i 1 * n.1 1 + R i 2 * n.1 2 = (rodriguesS2 a θ n).1 i :=
      hdot.symm.trans hmul
    simp only [L, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    exact_mod_cast hEq
  let Q' : MvPolynomial (Fin 3) ℂ := MvPolynomial.bind₁ L Q
  refine ⟨Q', ?_, fun n ↦ ?_⟩
  · rw [show Q' = ∑ d ∈ Q.support, MvPolynomial.C (Q.coeff d) *
        (L 0 ^ d 0 * L 1 ^ d 1 * L 2 ^ d 2) by
      dsimp [Q']
      conv_lhs => rw [Q.as_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun d _ ↦ aeval_monomial_fin3 L d (Q.coeff d)]
    refine (MvPolynomial.totalDegree_finset_sum _ _).trans (Finset.sup_le fun d hd ↦ ?_)
    have hdeg_d : d 0 + d 1 + d 2 ≤ M := by
      have h := (MvPolynomial.le_totalDegree hd).trans hQdeg
      have hs : d.sum (fun _ e ↦ e) = d 0 + d 1 + d 2 := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three]
      omega
    have hp0 : (L 0 ^ d 0).totalDegree ≤ d 0 := by
      calc (L 0 ^ d 0).totalDegree ≤ d 0 * (L 0).totalDegree := MvPolynomial.totalDegree_pow _ _
        _ ≤ d 0 * 1 := Nat.mul_le_mul_left _ (hL_deg 0)
        _ = d 0 := mul_one _
    have hp1 : (L 1 ^ d 1).totalDegree ≤ d 1 := by
      calc (L 1 ^ d 1).totalDegree ≤ d 1 * (L 1).totalDegree := MvPolynomial.totalDegree_pow _ _
        _ ≤ d 1 * 1 := Nat.mul_le_mul_left _ (hL_deg 1)
        _ = d 1 := mul_one _
    have hp2 : (L 2 ^ d 2).totalDegree ≤ d 2 := by
      calc (L 2 ^ d 2).totalDegree ≤ d 2 * (L 2).totalDegree := MvPolynomial.totalDegree_pow _ _
        _ ≤ d 2 * 1 := Nat.mul_le_mul_left _ (hL_deg 2)
        _ = d 2 := mul_one _
    calc (MvPolynomial.C (Q.coeff d) * (L 0 ^ d 0 * L 1 ^ d 1 * L 2 ^ d 2)).totalDegree
        ≤ (MvPolynomial.C (Q.coeff d)).totalDegree +
          (L 0 ^ d 0 * L 1 ^ d 1 * L 2 ^ d 2).totalDegree := MvPolynomial.totalDegree_mul _ _
      _ ≤ 0 + ((L 0 ^ d 0 * L 1 ^ d 1).totalDegree + (L 2 ^ d 2).totalDegree) := by
          rw [MvPolynomial.totalDegree_C]
          exact Nat.add_le_add_left (MvPolynomial.totalDegree_mul _ _) 0
      _ ≤ 0 + (((L 0 ^ d 0).totalDegree + (L 1 ^ d 1).totalDegree) + (L 2 ^ d 2).totalDegree) := by
          exact Nat.add_le_add_left (Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _) 0
      _ ≤ M := by omega
  · dsimp only
    rw [hQ (rodriguesS2 a θ n)]
    dsimp [Q']
    rw [eval_bind₁_fin3]
    have hfun : (fun i : Fin 3 ↦ ((rodriguesS2 a θ n).1 i : ℂ)) =
        (fun i : Fin 3 ↦ MvPolynomial.eval (fun k ↦ (n.1 k : ℂ)) (L i)) := by
      funext i; exact (hL_eval n i).symm
    rw [hfun]

lemma integral_cos_pow_mul_sin_pow_odd {a b : ℕ} (hodd : Odd (a + b)) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos φ ^ a * Real.sin φ ^ b = 0 := by
  have hc : Continuous (fun φ : ℝ ↦ Real.cos φ ^ a * Real.sin φ ^ b) :=
    (Real.continuous_cos.pow a).mul (Real.continuous_sin.pow b)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 Real.pi) (hc.intervalIntegrable Real.pi (2 * Real.pi))]
  have hshift : ∫ φ in Real.pi..(2 * Real.pi), Real.cos φ ^ a * Real.sin φ ^ b =
      ∫ φ in (0 : ℝ)..Real.pi, Real.cos (φ + Real.pi) ^ a * Real.sin (φ + Real.pi) ^ b := by
    have h := intervalIntegral.integral_comp_add_right
      (f := fun φ : ℝ ↦ Real.cos φ ^ a * Real.sin φ ^ b) Real.pi (a := (0 : ℝ)) (b := Real.pi)
    simpa [two_mul] using h.symm
  rw [hshift]
  have hneg : ∀ φ : ℝ, Real.cos (φ + Real.pi) ^ a * Real.sin (φ + Real.pi) ^ b =
      -(Real.cos φ ^ a * Real.sin φ ^ b) := fun φ ↦ by
    rw [Real.cos_add_pi, Real.sin_add_pi, neg_pow, neg_pow]
    have h1 : (-1 : ℝ) ^ a * (-1 : ℝ) ^ b = -1 := by
      rw [← pow_add]; exact hodd.neg_one_pow
    linear_combination (Real.cos φ ^ a * Real.sin φ ^ b) * h1
  simp_rw [hneg]
  rw [intervalIntegral.integral_neg, add_neg_cancel]

lemma exists_poly_azimuthal_avg {M : ℕ} (Q : MvPolynomial (Fin 3) ℂ) (hdeg : Q.totalDegree ≤ M) :
    ∃ q : ℂ[X], q.natDegree ≤ M ∧ ∀ u ∈ Set.Icc (-1 : ℝ) 1,
      q.eval (u : ℂ) = (1 / (2 * Real.pi : ℂ)) *
        ∫ φ in (0 : ℝ)..(2 * Real.pi), MvPolynomial.eval (fun i ↦ ((spherePtS2 u φ).1 i : ℂ)) Q := by
  classical
  let monPoly : (Fin 3 →₀ ℕ) → ℂ[X] := fun d ↦
    if Even (d 0 + d 1) then
      let r := (d 0 + d 1) / 2
      let Iab : ℝ := (1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos φ ^ (d 0) * Real.sin φ ^ (d 1)
      C (Q.coeff d * (Iab : ℂ)) * ((1 : ℂ[X]) - X ^ 2) ^ r * X ^ (d 2)
    else 0
  let q : ℂ[X] := ∑ d ∈ Q.support, monPoly d
  refine ⟨q, ?_, fun u hu ↦ ?_⟩
  · refine (natDegree_sum_le _ _).trans (Finset.sup_le fun d hd ↦ ?_)
    have hdeg_d : d 0 + d 1 + d 2 ≤ M := by
      have h := (MvPolynomial.le_totalDegree hd).trans hdeg
      have hs : d.sum (fun _ e ↦ e) = d 0 + d 1 + d 2 := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three]
      omega
    dsimp [monPoly]
    split_ifs with hev
    · have hr : 2 * ((d 0 + d 1) / 2) = d 0 + d 1 := by
        obtain ⟨k, hk⟩ := hev; omega
      have h1mX2 : ((1 : ℂ[X]) - X ^ 2).natDegree ≤ 2 := by
        calc ((1 : ℂ[X]) - X ^ 2).natDegree ≤ max (1 : ℂ[X]).natDegree (X ^ 2 : ℂ[X]).natDegree :=
              natDegree_sub_le _ _
          _ ≤ 2 := by simp [natDegree_X_pow]
      set c : ℂ := Q.coeff d *
        (((1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos φ ^ (d 0) * Real.sin φ ^ (d 1) : ℝ) : ℂ)
      calc (C c * ((1 : ℂ[X]) - X ^ 2) ^ ((d 0 + d 1) / 2) * X ^ (d 2)).natDegree
          ≤ (C c * ((1 : ℂ[X]) - X ^ 2) ^ ((d 0 + d 1) / 2)).natDegree +
            (X ^ (d 2) : ℂ[X]).natDegree := natDegree_mul_le
        _ ≤ ((C c : ℂ[X]).natDegree +
            (((1 : ℂ[X]) - X ^ 2) ^ ((d 0 + d 1) / 2)).natDegree) + d 2 := by
            rw [natDegree_X_pow]
            exact Nat.add_le_add_right natDegree_mul_le _
        _ ≤ (0 + ((d 0 + d 1) / 2) * 2) + d 2 := by
            rw [natDegree_C]
            have hp := (natDegree_pow_le (p := (1 : ℂ[X]) - X ^ 2) (n := (d 0 + d 1) / 2)).trans
              (Nat.mul_le_mul_left _ h1mX2)
            omega
        _ ≤ M := by omega
    · simp
  · have hclamp : max (-1 : ℝ) (min 1 u) = u := by rw [min_eq_right hu.2, max_eq_right hu.1]
    have h1u : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    have heval_Q : ∀ φ : ℝ,
        MvPolynomial.eval (fun i ↦ ((spherePtS2 u φ).1 i : ℂ)) Q =
          ∑ d ∈ Q.support, Q.coeff d *
            ((((Real.sqrt (1 - u ^ 2)) ^ (d 0 + d 1) * (u ^ (d 2) : ℝ) : ℝ) : ℂ) *
              (((Real.cos φ ^ (d 0) * Real.sin φ ^ (d 1) : ℝ) : ℂ))) := by
      intro φ
      conv_lhs => rw [Q.as_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Fin.prod_univ_three]
      simp only [spherePtS2, spherePtVec, mkVec3, hclamp, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      push_cast; rw [pow_add]; ring
    simp_rw [heval_Q]
    have hint_sum : ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ∑ d ∈ Q.support, Q.coeff d *
          ((((Real.sqrt (1 - u ^ 2)) ^ (d 0 + d 1) * (u ^ (d 2) : ℝ) : ℝ) : ℂ) *
            (((Real.cos φ ^ (d 0) * Real.sin φ ^ (d 1) : ℝ) : ℂ))) =
        ∑ d ∈ Q.support, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          Q.coeff d *
            ((((Real.sqrt (1 - u ^ 2)) ^ (d 0 + d 1) * (u ^ (d 2) : ℝ) : ℝ) : ℂ) *
              (((Real.cos φ ^ (d 0) * Real.sin φ ^ (d 1) : ℝ) : ℂ))) :=
      intervalIntegral.integral_finset_sum fun d _ ↦
        (continuous_const.mul (continuous_const.mul (Complex.continuous_ofReal.comp
          ((Real.continuous_cos.pow _).mul (Real.continuous_sin.pow _))))).intervalIntegrable 0 (2 * Real.pi)
    rw [hint_sum, Finset.mul_sum, eval_finset_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hcomm : ∫ φ in (0 : ℝ)..(2 * Real.pi), ((Real.cos φ ^ (d 0) * Real.sin φ ^ (d 1) : ℝ) : ℂ) =
        ((∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos φ ^ (d 0) * Real.sin φ ^ (d 1) : ℝ) : ℂ) := by
      have h := Complex.ofRealCLM.intervalIntegral_comp_comm
        (f := fun φ : ℝ ↦ Real.cos φ ^ (d 0) * Real.sin φ ^ (d 1))
        (((Real.continuous_cos.pow (d 0)).mul (Real.continuous_sin.pow (d 1))).intervalIntegrable
          (μ := MeasureTheory.volume) 0 (2 * Real.pi))
      simpa only [Complex.ofRealCLM_apply] using h
    rw [hcomm]
    dsimp [monPoly]
    split_ifs with hev
    · obtain ⟨r, hr⟩ := hev
      have hr_eq : (d 0 + d 1) / 2 = r := by omega
      have hpow_rt : Real.sqrt (1 - u ^ 2) ^ (d 0 + d 1) = (1 - u ^ 2) ^ r := by
        rw [show d 0 + d 1 = 2 * r by omega, pow_mul, Real.sq_sqrt h1u]
      rw [hr_eq, hpow_rt]
      simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_one, eval_X]
      push_cast; ring
    · have hodd : Odd (d 0 + d 1) := Nat.not_even_iff_odd.mp hev
      rw [integral_cos_pow_mul_sin_pow_odd hodd]
      simp

/-- **Lemma 5.2 (Spherical Nikolskii Inequality)** (Eq. 5.2, p. 15):
for every degree `M : ℕ` and every spherical polynomial `P : S² → ℂ` of degree at most `M`,
`‖P n‖ ≤ (M + 1)² * sphereNormIntegral (fun n' ↦ ‖P n'‖)` for all `n ∈ S²`. -/
theorem lemma_5_2_spherical_nikolskii_inequality
    (M : ℕ) (P : Sphere2 → ℂ) (hP : IsSphericalPoly M P) :
    ∀ n : Sphere2,
      ‖P n‖ ≤ ((M : ℝ) + 1) ^ 2 * sphereNormIntegral (fun n' ↦ ‖P n'‖) := by
  intro n
  obtain ⟨a, θ, haθ⟩ := exists_rodrigues_ez_eq n
  let Prot : Sphere2 → ℂ := fun n' ↦ P (rodriguesS2 a θ n')
  have hProt_poly : IsSphericalPoly M Prot := isSphericalPoly_comp_rodriguesS2 hP a θ
  obtain ⟨Q, hQdeg, hQ⟩ := hProt_poly
  obtain ⟨q, hq_deg, hq_eval⟩ := exists_poly_azimuthal_avg Q hQdeg
  have hq1 : q.eval 1 = P n := by
    have h1 := hq_eval 1 ⟨by norm_num, le_rfl⟩
    have hpt1 : ∀ φ : ℝ, spherePtS2 1 φ = ezS2 := fun φ ↦ by
      apply Subtype.ext; ext i; fin_cases i <;>
        simp [spherePtS2, spherePtVec, ezS2, mkVec3]
    have hrot_ez : rodriguesS2 a θ ezS2 = n := Subtype.ext haθ
    have hcongr : ∀ φ : ℝ, MvPolynomial.eval (fun i ↦ ((spherePtS2 1 φ).1 i : ℂ)) Q = P n := fun φ ↦ by
      rw [← hQ (spherePtS2 1 φ), hpt1 φ]; dsimp [Prot]; rw [hrot_ez]
    simp_rw [hcongr] at h1
    rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul] at h1
    have h2pi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num, h1]
    push_cast; field_simp [h2pi]
  have h1d := poly_nikolskii_one M q hq_deg
  rw [hq1] at h1d
  have hProt_cont : Continuous Prot :=
    (continuous_eval_sphere2 Q).congr fun n' ↦ (hQ n').symm
  have hP_cont : Continuous P := by
    obtain ⟨Q0, _, hQ0⟩ := hP
    exact (continuous_eval_sphere2 Q0).congr fun n' ↦ (hQ0 n').symm
  have hle_u : ∀ u ∈ Set.Icc (-1 : ℝ) 1,
      ‖q.eval (u : ℂ)‖ ≤ (1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi), ‖Prot (spherePtS2 u φ)‖ := by
    intro u hu
    rw [hq_eval u hu, norm_mul, norm_div, norm_one]
    have h2pi_norm : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
      have : (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [h2pi_norm]
    have hcongr : ∀ φ : ℝ, MvPolynomial.eval (fun i ↦ ((spherePtS2 u φ).1 i : ℂ)) Q = Prot (spherePtS2 u φ) :=
      fun φ ↦ (hQ (spherePtS2 u φ)).symm
    simp_rw [hcongr]
    exact mul_le_mul_of_nonneg_left
      (intervalIntegral.norm_integral_le_integral_norm (μ := MeasureTheory.volume)
        (a := (0 : ℝ)) (b := 2 * Real.pi) (by positivity))
      (by positivity)
  have houter_cont : Continuous (fun u : ℝ ↦ (1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi), ‖Prot (spherePtS2 u φ)‖) :=
    continuous_const.mul (continuous_intervalIntegral_of_continuous (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      (hProt_cont.norm.comp continuous_spherePtS2))
  have hint_le : (1 / 2) * ∫ u in (-1 : ℝ)..1, ‖q.eval (u : ℂ)‖ ≤ sphereNormIntegral (fun n' ↦ ‖Prot n'‖) := by
    have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (by norm_num : (-1 : ℝ) ≤ 1)
      ((q.continuous.comp Complex.continuous_ofReal).norm.intervalIntegrable (μ := MeasureTheory.volume) (-1) 1)
      (houter_cont.intervalIntegrable (μ := MeasureTheory.volume) (-1) 1) hle_u
    rw [intervalIntegral.integral_const_mul] at hmono
    dsimp only [Function.comp_apply] at hmono
    unfold sphereNormIntegral
    dsimp only
    calc (1 / 2 : ℝ) * ∫ u in (-1 : ℝ)..1, ‖q.eval (u : ℂ)‖
        ≤ (1 / 2 : ℝ) * ((1 / (2 * Real.pi)) *
            ∫ x in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), ‖Prot (spherePtS2 x φ)‖) :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = 1 / (4 * Real.pi) *
            ∫ u in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), ‖Prot (spherePtS2 u φ)‖ := by ring
  have hrot_eq : sphereNormIntegral (fun n' ↦ ‖Prot n'‖) = sphereNormIntegral (fun n' ↦ ‖P n'‖) :=
    sphereNormIntegral_rodriguesS2 a θ hP_cont.norm
  rw [hrot_eq] at hint_le
  exact h1d.trans (mul_le_mul_of_nonneg_left hint_le (sq_nonneg _))

end Hudson
