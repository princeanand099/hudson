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

/-!
# Adjoint Ladder Algebra and Orthonormal Irreducible Tensor Basis

Constructs the `(2j+1)²`-element orthonormal irreducible spherical tensor basis
`tensorONB twoJ : TensorIdx twoJ → SpinOp twoJ` via iterated adjoint ladder operators
on `q_l(J_z)`, and proves completeness (`tensorONB_expand`).
-/

open scoped Matrix ComplexConjugate BigOperators Polynomial
open Polynomial

namespace Hudson

lemma adOp_jacobi {twoJ : ℕ} (X Y A : SpinOp twoJ) :
    adOp X (adOp Y A) - adOp Y (adOp X A) = adOp (adOp X Y) A := by
  unfold adOp; noncomm_ring

lemma adOp_add_left {twoJ : ℕ} (X Y A : SpinOp twoJ) :
    adOp (X + Y) A = adOp X A + adOp Y A := by
  unfold adOp; noncomm_ring

lemma adOp_smul_left {twoJ : ℕ} (c : ℂ) (X A : SpinOp twoJ) :
    adOp (c • X) A = c • adOp X A := by
  unfold adOp; simp [Matrix.smul_mul, Matrix.mul_smul, smul_sub]

lemma adOp_sub {twoJ : ℕ} (X A B : SpinOp twoJ) :
    adOp X (A - B) = adOp X A - adOp X B := by
  unfold adOp; noncomm_ring

lemma adOp_neg {twoJ : ℕ} (X A : SpinOp twoJ) :
    adOp X (-A) = -adOp X A := by
  unfold adOp; noncomm_ring

lemma adOp_spinJz_spinJp (twoJ : ℕ) :
    adOp (spinJz twoJ) (spinJp twoJ) = spinJp twoJ := by
  ext r c
  unfold adOp spinJz spinJp
  rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hrc : r.val = c.val + 1
  · simp only [Matrix.of_apply, hrc, ↓reduceIte]
    have hdiff : ((spinM twoJ r : ℝ) : ℂ) - ((spinM twoJ c : ℝ) : ℂ) = 1 := by
      unfold spinM; push_cast [hrc]; ring
    linear_combination ((((Real.sqrt (((c.val : ℝ) + 1) * ((twoJ : ℝ) - (c.val : ℝ))) : ℝ) : ℂ)) * hdiff)
  · simp [hrc]

lemma adOp_spinJz_spinJm (twoJ : ℕ) :
    adOp (spinJz twoJ) (spinJm twoJ) = -spinJm twoJ := by
  have h := congr_arg Matrix.conjTranspose (adOp_spinJz_spinJp twoJ)
  unfold adOp at h ⊢
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    (spinJz_isHermitian twoJ).eq] at h
  change spinJm twoJ * spinJz twoJ - spinJz twoJ * spinJm twoJ = spinJm twoJ at h
  rw [← h]; noncomm_ring

lemma adOp_spinJp_spinJm (twoJ : ℕ) :
    adOp (spinJp twoJ) (spinJm twoJ) = (2 : ℂ) • spinJz twoJ := by
  ext r c
  unfold adOp spinJp spinJm spinJz
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.diagonal_apply]
  have h1 : ∑ k : Fin (twoJ + 1),
      (if r.val = k.val + 1 then ((Real.sqrt (((k.val : ℝ) + 1) * ((twoJ : ℝ) - (k.val : ℝ))) : ℝ) : ℂ) else 0) *
      (if c.val = k.val + 1 then ((Real.sqrt (((k.val : ℝ) + 1) * ((twoJ : ℝ) - (k.val : ℝ))) : ℝ) : ℂ) else 0) =
      if r = c then
        if r.val = 0 then 0
        else ((((r.val : ℝ)) * ((twoJ : ℝ) - ((r.val : ℝ) - 1)) : ℝ) : ℂ)
      else 0 := by
    by_cases hrc : r = c
    · subst hrc
      rw [if_pos rfl]
      by_cases hr0 : r.val = 0
      · rw [if_pos hr0]
        refine Finset.sum_eq_zero fun k _ ↦ by
          have : r.val ≠ k.val + 1 := by omega
          simp [this]
      · rw [if_neg hr0]
        let k0 : Fin (twoJ + 1) := ⟨r.val - 1, by omega⟩
        rw [Finset.sum_eq_single k0]
        · have hk0 : r.val = k0.val + 1 := by dsimp [k0]; omega
          rw [if_pos hk0, if_pos hk0]
          have hnn : 0 ≤ ((k0.val : ℝ) + 1) * ((twoJ : ℝ) - (k0.val : ℝ)) := by
            have hk_le : (k0.val : ℝ) ≤ (twoJ : ℝ) := by exact_mod_cast (show k0.val ≤ twoJ by omega)
            have hk_nn : (0 : ℝ) ≤ (k0.val : ℝ) := Nat.cast_nonneg _
            nlinarith
          have hsq : Real.sqrt (((k0.val : ℝ) + 1) * ((twoJ : ℝ) - (k0.val : ℝ))) *
              Real.sqrt (((k0.val : ℝ) + 1) * ((twoJ : ℝ) - (k0.val : ℝ))) =
              ((k0.val : ℝ) + 1) * ((twoJ : ℝ) - (k0.val : ℝ)) := Real.mul_self_sqrt hnn
          rw [← Complex.ofReal_mul, hsq]
          have hkval : (k0.val : ℝ) = (r.val : ℝ) - 1 := by
            dsimp [k0]; rw [Nat.cast_sub (by omega : 1 ≤ r.val), Nat.cast_one]
          rw [hkval]; congr 1; ring
        · intro k _ hk
          have hne : r.val ≠ k.val + 1 := by
            intro heq; apply hk; ext; dsimp [k0]; omega
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hrc]
      refine Finset.sum_eq_zero fun k _ ↦ by
        by_cases h1 : r.val = k.val + 1
        · have h2 : c.val ≠ k.val + 1 := fun h2 ↦ hrc (Fin.ext (by omega))
          simp [h2]
        · simp [h1]
  have h2 : ∑ k : Fin (twoJ + 1),
      (if k.val = r.val + 1 then ((Real.sqrt (((r.val : ℝ) + 1) * ((twoJ : ℝ) - (r.val : ℝ))) : ℝ) : ℂ) else 0) *
      (if k.val = c.val + 1 then ((Real.sqrt (((c.val : ℝ) + 1) * ((twoJ : ℝ) - (c.val : ℝ))) : ℝ) : ℂ) else 0) =
      if r = c then
        if r.val = twoJ then 0
        else ((((r.val : ℝ) + 1) * ((twoJ : ℝ) - (r.val : ℝ)) : ℝ) : ℂ)
      else 0 := by
    by_cases hrc : r = c
    · subst hrc
      rw [if_pos rfl]
      by_cases hrt : r.val = twoJ
      · rw [if_pos hrt]
        refine Finset.sum_eq_zero fun k _ ↦ by
          have : k.val ≠ r.val + 1 := by omega
          simp [this]
      · rw [if_neg hrt]
        let k0 : Fin (twoJ + 1) := ⟨r.val + 1, by omega⟩
        rw [Finset.sum_eq_single k0]
        · have hk0 : k0.val = r.val + 1 := rfl
          rw [if_pos hk0, if_pos hk0]
          have hnn : 0 ≤ ((r.val : ℝ) + 1) * ((twoJ : ℝ) - (r.val : ℝ)) := by
            have hr_le : (r.val : ℝ) ≤ (twoJ : ℝ) := by exact_mod_cast (show r.val ≤ twoJ by omega)
            have hr_nn : (0 : ℝ) ≤ (r.val : ℝ) := Nat.cast_nonneg _
            nlinarith
          have hsq : Real.sqrt (((r.val : ℝ) + 1) * ((twoJ : ℝ) - (r.val : ℝ))) *
              Real.sqrt (((r.val : ℝ) + 1) * ((twoJ : ℝ) - (r.val : ℝ))) =
              ((r.val : ℝ) + 1) * ((twoJ : ℝ) - (r.val : ℝ)) := Real.mul_self_sqrt hnn
          rw [← Complex.ofReal_mul, hsq]
        · intro k _ hk
          have hne : k.val ≠ r.val + 1 := by
            intro heq; apply hk; ext; dsimp [k0]; omega
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hrc]
      refine Finset.sum_eq_zero fun k _ ↦ by
        by_cases h1 : k.val = r.val + 1
        · have h2 : k.val ≠ c.val + 1 := fun h2 ↦ hrc (Fin.ext (by omega))
          simp [h2]
        · simp [h1]
  have h1' : ∑ k : Fin (twoJ + 1),
      Matrix.of (fun i k : Fin (twoJ + 1) ↦
        if i.val = k.val + 1 then ((Real.sqrt (((k.val : ℝ) + 1) * ((twoJ : ℝ) - (k.val : ℝ))) : ℝ) : ℂ) else 0) r k *
      (Matrix.of (fun i k : Fin (twoJ + 1) ↦
        if i.val = k.val + 1 then ((Real.sqrt (((k.val : ℝ) + 1) * ((twoJ : ℝ) - (k.val : ℝ))) : ℝ) : ℂ) else 0))ᴴ k c =
      if r = c then
        if r.val = 0 then 0
        else ((((r.val : ℝ)) * ((twoJ : ℝ) - ((r.val : ℝ) - 1)) : ℝ) : ℂ)
      else 0 := by
    convert h1 using 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Matrix.of_apply, Matrix.conjTranspose_apply, apply_ite star, star_zero,
      Complex.star_def, Complex.conj_ofReal]
  have h2' : ∑ k : Fin (twoJ + 1),
      (Matrix.of (fun i k : Fin (twoJ + 1) ↦
        if i.val = k.val + 1 then ((Real.sqrt (((k.val : ℝ) + 1) * ((twoJ : ℝ) - (k.val : ℝ))) : ℝ) : ℂ) else 0))ᴴ r k *
      Matrix.of (fun i k : Fin (twoJ + 1) ↦
        if i.val = k.val + 1 then ((Real.sqrt (((k.val : ℝ) + 1) * ((twoJ : ℝ) - (k.val : ℝ))) : ℝ) : ℂ) else 0) k c =
      if r = c then
        if r.val = twoJ then 0
        else ((((r.val : ℝ) + 1) * ((twoJ : ℝ) - (r.val : ℝ)) : ℝ) : ℂ)
      else 0 := by
    convert h2 using 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Matrix.of_apply, Matrix.conjTranspose_apply, apply_ite star, star_zero,
      Complex.star_def, Complex.conj_ofReal]
  rw [h1', h2']
  by_cases hrc : r = c
  · subst hrc
    simp only [↓reduceIte, spinM]
    split_ifs with h0 ht
    · have : (twoJ : ℝ) = 0 := by exact_mod_cast (by omega : twoJ = 0)
      have : (r.val : ℝ) = 0 := by exact_mod_cast h0
      push_cast; simp [this, ‹(twoJ : ℝ) = 0›]
    · have hr0 : (r.val : ℝ) = 0 := by exact_mod_cast h0
      push_cast; rw [hr0]; ring
    · have hrt : (r.val : ℝ) = (twoJ : ℝ) := by exact_mod_cast ht
      push_cast; rw [hrt]; ring
    · push_cast; ring
  · simp [hrc]

lemma ad_Jm_ad_Jp {twoJ : ℕ} (A : SpinOp twoJ) :
    adOp (spinJm twoJ) (adOp (spinJp twoJ) A) =
      adCasimir A - adOp (spinJz twoJ) (adOp (spinJz twoJ) A) - adOp (spinJz twoJ) A := by
  have hxy := ad_Jx_sq_add_Jy_sq A
  have hjac : adOp (spinJp twoJ) (adOp (spinJm twoJ) A) - adOp (spinJm twoJ) (adOp (spinJp twoJ) A) =
      (2 : ℂ) • adOp (spinJz twoJ) A := by
    rw [adOp_jacobi, adOp_spinJp_spinJm, adOp_smul_left]
  have hcas : adCasimir A = (1 / 2 : ℂ) • (adOp (spinJp twoJ) (adOp (spinJm twoJ) A) +
      adOp (spinJm twoJ) (adOp (spinJp twoJ) A)) + adOp (spinJz twoJ) (adOp (spinJz twoJ) A) := by
    unfold adCasimir; rw [hxy]
  ext r c
  have h1 := congr_fun (congr_fun hcas r) c
  have h2 := congr_fun (congr_fun hjac r) c
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h1 h2 ⊢
  linear_combination h1 - (1 / 2 : ℂ) * h2

lemma ad_Jp_ad_Jm {twoJ : ℕ} (A : SpinOp twoJ) :
    adOp (spinJp twoJ) (adOp (spinJm twoJ) A) =
      adCasimir A - adOp (spinJz twoJ) (adOp (spinJz twoJ) A) + adOp (spinJz twoJ) A := by
  have hjac : adOp (spinJp twoJ) (adOp (spinJm twoJ) A) - adOp (spinJm twoJ) (adOp (spinJp twoJ) A) =
      (2 : ℂ) • adOp (spinJz twoJ) A := by
    rw [adOp_jacobi, adOp_spinJp_spinJm, adOp_smul_left]
  have hjm := ad_Jm_ad_Jp A
  ext r c
  have h1 := congr_fun (congr_fun hjm r) c
  have h2 := congr_fun (congr_fun hjac r) c
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h1 h2 ⊢
  linear_combination h1 + h2

lemma adCasimir_comm_adOp_Jp {twoJ : ℕ} (A : SpinOp twoJ) :
    adCasimir (adOp (spinJp twoJ) A) = adOp (spinJp twoJ) (adCasimir A) := by
  have hjac_pm : adOp (spinJp twoJ) (adOp (spinJm twoJ) (adOp (spinJp twoJ) A)) =
      adOp (spinJm twoJ) (adOp (spinJp twoJ) (adOp (spinJp twoJ) A)) +
        (2 : ℂ) • adOp (spinJz twoJ) (adOp (spinJp twoJ) A) := by
    have h := adOp_jacobi (spinJp twoJ) (spinJm twoJ) (adOp (spinJp twoJ) A)
    rw [adOp_spinJp_spinJm, adOp_smul_left] at h
    exact eq_add_of_sub_eq' h
  have hjac_zp : ∀ B : SpinOp twoJ,
      adOp (spinJp twoJ) (adOp (spinJz twoJ) B) =
        adOp (spinJz twoJ) (adOp (spinJp twoJ) B) - adOp (spinJp twoJ) B := fun B ↦ by
    have h := adOp_jacobi (spinJz twoJ) (spinJp twoJ) B
    rw [adOp_spinJz_spinJp] at h
    exact eq_sub_of_add_eq' (eq_add_of_sub_eq h).symm
  have hcasA : adCasimir A = adOp (spinJm twoJ) (adOp (spinJp twoJ) A) +
      adOp (spinJz twoJ) (adOp (spinJz twoJ) A) + adOp (spinJz twoJ) A := by
    have h := ad_Jm_ad_Jp A
    ext r c; have hc := congr_fun (congr_fun h r) c
    simp only [Matrix.add_apply, Matrix.sub_apply] at hc ⊢; linear_combination -hc
  have hcasJpA : adCasimir (adOp (spinJp twoJ) A) =
      adOp (spinJm twoJ) (adOp (spinJp twoJ) (adOp (spinJp twoJ) A)) +
      adOp (spinJz twoJ) (adOp (spinJz twoJ) (adOp (spinJp twoJ) A)) +
      adOp (spinJz twoJ) (adOp (spinJp twoJ) A) := by
    have h := ad_Jm_ad_Jp (adOp (spinJp twoJ) A)
    ext r c; have hc := congr_fun (congr_fun h r) c
    simp only [Matrix.add_apply, Matrix.sub_apply] at hc ⊢; linear_combination -hc
  rw [hcasA, adOp_add, adOp_add, hjac_pm, hjac_zp, hjac_zp, adOp_sub, hjac_zp, hcasJpA]
  ext r c; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring

lemma adCasimir_comm_adOp_Jm {twoJ : ℕ} (A : SpinOp twoJ) :
    adCasimir (adOp (spinJm twoJ) A) = adOp (spinJm twoJ) (adCasimir A) := by
  have hjac_mp : adOp (spinJm twoJ) (adOp (spinJp twoJ) (adOp (spinJm twoJ) A)) =
      adOp (spinJp twoJ) (adOp (spinJm twoJ) (adOp (spinJm twoJ) A)) -
        (2 : ℂ) • adOp (spinJz twoJ) (adOp (spinJm twoJ) A) := by
    have h := adOp_jacobi (spinJp twoJ) (spinJm twoJ) (adOp (spinJm twoJ) A)
    rw [adOp_spinJp_spinJm, adOp_smul_left] at h
    exact eq_sub_of_add_eq' (eq_add_of_sub_eq h).symm
  have hjac_zm : ∀ B : SpinOp twoJ,
      adOp (spinJm twoJ) (adOp (spinJz twoJ) B) =
        adOp (spinJz twoJ) (adOp (spinJm twoJ) B) + adOp (spinJm twoJ) B := fun B ↦ by
    have h := adOp_jacobi (spinJz twoJ) (spinJm twoJ) B
    rw [adOp_spinJz_spinJm, adOp_neg] at h
    ext r c; have hc := congr_fun (congr_fun h r) c
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply] at hc ⊢; linear_combination -hc
  have hcasA : adCasimir A = adOp (spinJp twoJ) (adOp (spinJm twoJ) A) +
      adOp (spinJz twoJ) (adOp (spinJz twoJ) A) - adOp (spinJz twoJ) A := by
    have h := ad_Jp_ad_Jm A
    ext r c; have hc := congr_fun (congr_fun h r) c
    simp only [Matrix.add_apply, Matrix.sub_apply] at hc ⊢; linear_combination -hc
  have hcasJmA : adCasimir (adOp (spinJm twoJ) A) =
      adOp (spinJp twoJ) (adOp (spinJm twoJ) (adOp (spinJm twoJ) A)) +
      adOp (spinJz twoJ) (adOp (spinJz twoJ) (adOp (spinJm twoJ) A)) -
      adOp (spinJz twoJ) (adOp (spinJm twoJ) A) := by
    have h := ad_Jp_ad_Jm (adOp (spinJm twoJ) A)
    ext r c; have hc := congr_fun (congr_fun h r) c
    simp only [Matrix.add_apply, Matrix.sub_apply] at hc ⊢; linear_combination -hc
  rw [hcasA, adOp_sub, adOp_add, hjac_mp, hjac_zm, hjac_zm, adOp_add, hjac_zm, hcasJmA]
  ext r c; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring

lemma trace_conjTranspose_adOp_Jp {twoJ : ℕ} (A B : SpinOp twoJ) :
    ((adOp (spinJp twoJ) A)ᴴ * B).trace = (Aᴴ * adOp (spinJm twoJ) B).trace := by
  unfold adOp
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub]
  change (Aᴴ * spinJm twoJ * B).trace - (spinJm twoJ * Aᴴ * B).trace =
    (Aᴴ * (spinJm twoJ * B)).trace - (Aᴴ * (B * spinJm twoJ)).trace
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_cycle (spinJm twoJ) Aᴴ B, Matrix.mul_assoc]

lemma trace_conjTranspose_adOp_Jm {twoJ : ℕ} (A B : SpinOp twoJ) :
    ((adOp (spinJm twoJ) A)ᴴ * B).trace = (Aᴴ * adOp (spinJp twoJ) B).trace := by
  unfold adOp
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub]
  have hjm : (spinJm twoJ)ᴴ = spinJp twoJ := Matrix.conjTranspose_conjTranspose _
  rw [hjm, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_cycle (spinJp twoJ) Aᴴ B, Matrix.mul_assoc]

/-- Iterated ladder operator applied to `q_l(J_z)`. -/
noncomputable def tensorRaw (twoJ : ℕ) (l : Fin (twoJ + 1)) (k : Fin (2 * l.val + 1)) : SpinOp twoJ :=
  if l.val ≤ k.val then
    (adOp (spinJp twoJ))^[k.val - l.val] (evalRealPolyOp (discPoly twoJ l) (spinJz twoJ))
  else
    (adOp (spinJm twoJ))^[l.val - k.val] (evalRealPolyOp (discPoly twoJ l) (spinJz twoJ))

lemma adCasimir_iter_Jp (twoJ : ℕ) (l : Fin (twoJ + 1)) (a : ℕ) :
    adCasimir ((adOp (spinJp twoJ))^[a] (evalRealPolyOp (discPoly twoJ l) (spinJz twoJ))) =
      (((l.val : ℝ) * ((l.val : ℝ) + 1) : ℝ) : ℂ) •
        (adOp (spinJp twoJ))^[a] (evalRealPolyOp (discPoly twoJ l) (spinJz twoJ)) := by
  induction a with
  | zero => exact adCasimir_discPoly_Jz twoJ l
  | succ m ih =>
    rw [Function.iterate_succ_apply', adCasimir_comm_adOp_Jp, ih, adOp_smul]

lemma adCasimir_iter_Jm (twoJ : ℕ) (l : Fin (twoJ + 1)) (a : ℕ) :
    adCasimir ((adOp (spinJm twoJ))^[a] (evalRealPolyOp (discPoly twoJ l) (spinJz twoJ))) =
      (((l.val : ℝ) * ((l.val : ℝ) + 1) : ℝ) : ℂ) •
        (adOp (spinJm twoJ))^[a] (evalRealPolyOp (discPoly twoJ l) (spinJz twoJ)) := by
  induction a with
  | zero => exact adCasimir_discPoly_Jz twoJ l
  | succ m ih =>
    rw [Function.iterate_succ_apply', adCasimir_comm_adOp_Jm, ih, adOp_smul]

lemma adJz_iter_Jp (twoJ : ℕ) (l : Fin (twoJ + 1)) (a : ℕ) :
    adOp (spinJz twoJ) ((adOp (spinJp twoJ))^[a] (evalRealPolyOp (discPoly twoJ l) (spinJz twoJ))) =
      (a : ℂ) • (adOp (spinJp twoJ))^[a] (evalRealPolyOp (discPoly twoJ l) (spinJz twoJ)) := by
  induction a with
  | zero =>
    simp only [Function.iterate_zero_apply, Nat.cast_zero, zero_smul]
    unfold adOp spinJz
    rw [evalRealPolyOp_diagonal, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    have : (fun i ↦ ((spinM twoJ i : ℝ) : ℂ) * ((Polynomial.eval (spinM twoJ i) (discPoly twoJ l) : ℝ) : ℂ)) =
        (fun i ↦ ((Polynomial.eval (spinM twoJ i) (discPoly twoJ l) : ℝ) : ℂ) * ((spinM twoJ i : ℝ) : ℂ)) := by
      funext i; ring
    rw [this, sub_self]
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have hjac := adOp_jacobi (spinJz twoJ) (spinJp twoJ)
      ((adOp (spinJp twoJ))^[m] (evalRealPolyOp (discPoly twoJ l) (spinJz twoJ)))
    rw [adOp_spinJz_spinJp, ih, adOp_smul] at hjac
    have heq := eq_add_of_sub_eq hjac
    rw [heq, Nat.cast_add, Nat.cast_one, add_smul, one_smul, add_comm]

lemma adJz_iter_Jm (twoJ : ℕ) (l : Fin (twoJ + 1)) (a : ℕ) :
    adOp (spinJz twoJ) ((adOp (spinJm twoJ))^[a] (evalRealPolyOp (discPoly twoJ l) (spinJz twoJ))) =
      (-(a : ℂ)) • (adOp (spinJm twoJ))^[a] (evalRealPolyOp (discPoly twoJ l) (spinJz twoJ)) := by
  induction a with
  | zero =>
    simp only [Function.iterate_zero_apply, Nat.cast_zero, neg_zero, zero_smul]
    unfold adOp spinJz
    rw [evalRealPolyOp_diagonal, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    have : (fun i ↦ ((spinM twoJ i : ℝ) : ℂ) * ((Polynomial.eval (spinM twoJ i) (discPoly twoJ l) : ℝ) : ℂ)) =
        (fun i ↦ ((Polynomial.eval (spinM twoJ i) (discPoly twoJ l) : ℝ) : ℂ) * ((spinM twoJ i : ℝ) : ℂ)) := by
      funext i; ring
    rw [this, sub_self]
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have hjac := adOp_jacobi (spinJz twoJ) (spinJm twoJ)
      ((adOp (spinJm twoJ))^[m] (evalRealPolyOp (discPoly twoJ l) (spinJz twoJ)))
    rw [adOp_spinJz_spinJm, adOp_neg, ih, adOp_smul] at hjac
    have heq := eq_add_of_sub_eq hjac
    rw [heq, Nat.cast_add, Nat.cast_one]
    ext r c; simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]; ring

lemma adCasimir_tensorRaw (twoJ : ℕ) (l : Fin (twoJ + 1)) (k : Fin (2 * l.val + 1)) :
    adCasimir (tensorRaw twoJ l k) =
      (((l.val : ℝ) * ((l.val : ℝ) + 1) : ℝ) : ℂ) • tensorRaw twoJ l k := by
  unfold tensorRaw
  split_ifs
  · exact adCasimir_iter_Jp twoJ l _
  · exact adCasimir_iter_Jm twoJ l _

lemma adJz_tensorRaw (twoJ : ℕ) (l : Fin (twoJ + 1)) (k : Fin (2 * l.val + 1)) :
    adOp (spinJz twoJ) (tensorRaw twoJ l k) =
      (((k.val : ℤ) - (l.val : ℤ) : ℤ) : ℂ) • tensorRaw twoJ l k := by
  unfold tensorRaw
  split_ifs with h
  · rw [adJz_iter_Jp]
    congr 1; push_cast [Nat.cast_sub h]; ring
  · rw [adJz_iter_Jm]
    have hlt : k.val ≤ l.val := by omega
    congr 1; push_cast [Nat.cast_sub hlt]; ring

lemma tensorRaw_normSq_pos (twoJ : ℕ) (l : Fin (twoJ + 1)) (k : Fin (2 * l.val + 1)) :
    ∃ r : ℝ, 0 < r ∧ ((tensorRaw twoJ l k)ᴴ * tensorRaw twoJ l k).trace = (r : ℂ) := by
  have hbase : ((evalRealPolyOp (discPoly twoJ l) (spinJz twoJ))ᴴ *
      evalRealPolyOp (discPoly twoJ l) (spinJz twoJ)).trace = (1 : ℝ) := by
    rw [(evalRealPolyOp_isHermitian _ (spinJz_isHermitian twoJ)).eq,
      evalRealPolyOp_diagonal, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    have h := discPoly_orthonormal twoJ l l
    rw [if_pos rfl] at h
    unfold discIP at h
    exact_mod_cast h
  have hJp : ∀ a : ℕ, a ≤ l.val →
      ∃ r : ℝ, 0 < r ∧
        (((adOp (spinJp twoJ))^[a] (evalRealPolyOp (discPoly twoJ l) (spinJz twoJ)))ᴴ *
          (adOp (spinJp twoJ))^[a] (evalRealPolyOp (discPoly twoJ l) (spinJz twoJ))).trace = (r : ℂ) := by
    intro a ha
    induction a with
    | zero => exact ⟨1, one_pos, hbase⟩
    | succ m ih =>
      obtain ⟨rm, hrm_pos, hrm_eq⟩ := ih (by omega)
      set X := (adOp (spinJp twoJ))^[m] (evalRealPolyOp (discPoly twoJ l) (spinJz twoJ))
      have hstep : ((adOp (spinJp twoJ) X)ᴴ * adOp (spinJp twoJ) X).trace =
          (((l.val : ℝ) * ((l.val : ℝ) + 1) - (m : ℝ) * ((m : ℝ) + 1) : ℝ) : ℂ) *
            (Xᴴ * X).trace := by
        rw [trace_conjTranspose_adOp_Jp, ad_Jm_ad_Jp, adCasimir_iter_Jp, adJz_iter_Jp, adOp_smul,
          adJz_iter_Jp, smul_smul]
        have hcomb : (((l.val : ℝ) * ((l.val : ℝ) + 1) : ℝ) : ℂ) • X - ((m : ℂ) * (m : ℂ)) • X - (m : ℂ) • X =
            (((l.val : ℝ) * ((l.val : ℝ) + 1) - (m : ℝ) * ((m : ℝ) + 1) : ℝ) : ℂ) • X := by
          ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
        rw [hcomb, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      have hcoeff_pos : 0 < (l.val : ℝ) * ((l.val : ℝ) + 1) - (m : ℝ) * ((m : ℝ) + 1) := by
        have hml : (m : ℝ) < (l.val : ℝ) := by exact_mod_cast (show m < l.val by omega)
        have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
        nlinarith
      refine ⟨((l.val : ℝ) * ((l.val : ℝ) + 1) - (m : ℝ) * ((m : ℝ) + 1)) * rm,
        mul_pos hcoeff_pos hrm_pos, ?_⟩
      rw [Function.iterate_succ_apply', hstep, hrm_eq, Complex.ofReal_mul]
  have hJm : ∀ a : ℕ, a ≤ l.val →
      ∃ r : ℝ, 0 < r ∧
        (((adOp (spinJm twoJ))^[a] (evalRealPolyOp (discPoly twoJ l) (spinJz twoJ)))ᴴ *
          (adOp (spinJm twoJ))^[a] (evalRealPolyOp (discPoly twoJ l) (spinJz twoJ))).trace = (r : ℂ) := by
    intro a ha
    induction a with
    | zero => exact ⟨1, one_pos, hbase⟩
    | succ m ih =>
      obtain ⟨rm, hrm_pos, hrm_eq⟩ := ih (by omega)
      set X := (adOp (spinJm twoJ))^[m] (evalRealPolyOp (discPoly twoJ l) (spinJz twoJ))
      have hstep : ((adOp (spinJm twoJ) X)ᴴ * adOp (spinJm twoJ) X).trace =
          (((l.val : ℝ) * ((l.val : ℝ) + 1) - (m : ℝ) * ((m : ℝ) + 1) : ℝ) : ℂ) *
            (Xᴴ * X).trace := by
        rw [trace_conjTranspose_adOp_Jm, ad_Jp_ad_Jm, adCasimir_iter_Jm, adJz_iter_Jm, adOp_smul,
          adJz_iter_Jm, smul_smul]
        have hcomb : (((l.val : ℝ) * ((l.val : ℝ) + 1) : ℝ) : ℂ) • X - (-(m : ℂ) * -(m : ℂ)) • X + (-(m : ℂ)) • X =
            (((l.val : ℝ) * ((l.val : ℝ) + 1) - (m : ℝ) * ((m : ℝ) + 1) : ℝ) : ℂ) • X := by
          ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
        rw [hcomb, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      have hcoeff_pos : 0 < (l.val : ℝ) * ((l.val : ℝ) + 1) - (m : ℝ) * ((m : ℝ) + 1) := by
        have hml : (m : ℝ) < (l.val : ℝ) := by exact_mod_cast (show m < l.val by omega)
        have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
        nlinarith
      refine ⟨((l.val : ℝ) * ((l.val : ℝ) + 1) - (m : ℝ) * ((m : ℝ) + 1)) * rm,
        mul_pos hcoeff_pos hrm_pos, ?_⟩
      rw [Function.iterate_succ_apply', hstep, hrm_eq, Complex.ofReal_mul]
  unfold tensorRaw
  split_ifs with h
  · exact hJp (k.val - l.val) (by omega)
  · exact hJm (l.val - k.val) (by omega)

/-- Index type `Σ l : Fin (twoJ + 1), Fin (2 * l.val + 1)` of size `(twoJ + 1)²`. -/
abbrev TensorIdx (twoJ : ℕ) := Σ l : Fin (twoJ + 1), Fin (2 * l.val + 1)

lemma card_tensorIdx (twoJ : ℕ) : Fintype.card (TensorIdx twoJ) = (twoJ + 1) ^ 2 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have hsum : ∀ n : ℕ, ∑ l : Fin n, (2 * l.val + 1) = n ^ 2 := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.coe_castSucc, Fin.val_last, ih]
      ring
  exact hsum (twoJ + 1)

/-- Orthonormal irreducible tensor basis of `SpinOp twoJ`. -/
noncomputable def tensorONB (twoJ : ℕ) (p : TensorIdx twoJ) : SpinOp twoJ :=
  let r := ((tensorRaw twoJ p.1 p.2)ᴴ * tensorRaw twoJ p.1 p.2).trace.re
  ((1 / Real.sqrt r : ℝ) : ℂ) • tensorRaw twoJ p.1 p.2

lemma tensorONB_orthonormal (twoJ : ℕ) (p q : TensorIdx twoJ) :
    ((tensorONB twoJ p)ᴴ * tensorONB twoJ q).trace = if p = q then 1 else 0 := by
  obtain ⟨rp, hrp_pos, hrp_eq⟩ := tensorRaw_normSq_pos twoJ p.1 p.2
  obtain ⟨rq, hrq_pos, hrq_eq⟩ := tensorRaw_normSq_pos twoJ q.1 q.2
  by_cases hpq : p = q
  · subst hpq
    rw [if_pos rfl]
    unfold tensorONB
    rw [hrp_eq, Complex.ofReal_re, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, hrp_eq]
    simp only [Complex.star_def, Complex.conj_ofReal]
    have hsq : Real.sqrt rp * Real.sqrt rp = rp := Real.mul_self_sqrt hrp_pos.le
    have hne : ((Real.sqrt rp : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hrp_pos).ne'
    have hsqC : ((Real.sqrt rp : ℝ) : ℂ) * ((Real.sqrt rp : ℝ) : ℂ) = (rp : ℂ) := by
      exact_mod_cast hsq
    rw [← hsqC]; push_cast; field_simp [hne]
  · rw [if_neg hpq]
    unfold tensorONB
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
      Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
    suffices horth : ((tensorRaw twoJ p.1 p.2)ᴴ * tensorRaw twoJ q.1 q.2).trace = 0 by
      rw [horth, mul_zero, mul_zero]
    by_cases hl : p.1 = q.1
    · have hsym : ((adOp (spinJz twoJ) (tensorRaw twoJ p.1 p.2))ᴴ * tensorRaw twoJ q.1 q.2).trace =
          ((tensorRaw twoJ p.1 p.2)ᴴ * adOp (spinJz twoJ) (tensorRaw twoJ q.1 q.2)).trace := by
        have h := trace_conjTranspose_adOp (spinJz twoJ) (tensorRaw twoJ p.1 p.2) (tensorRaw twoJ q.1 q.2)
        rw [(spinJz_isHermitian twoJ).eq] at h
        exact h
      rw [adJz_tensorRaw, adJz_tensorRaw, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul] at hsym
      simp only [Complex.star_def, map_intCast] at hsym
      have hne_eig : (((p.2.val : ℤ) - (p.1.val : ℤ) : ℤ) : ℂ) ≠ (((q.2.val : ℤ) - (q.1.val : ℤ) : ℤ) : ℂ) := by
        intro heq
        have hint : (p.2.val : ℤ) - (p.1.val : ℤ) = (q.2.val : ℤ) - (q.1.val : ℤ) := Int.cast_injective heq
        apply hpq
        rcases p with ⟨lp, kp⟩; rcases q with ⟨lq, kq⟩
        dsimp at hl hint; subst hl
        congr 1; ext; omega
      have hmul0 : ((((p.2.val : ℤ) - (p.1.val : ℤ) : ℤ) : ℂ) - (((q.2.val : ℤ) - (q.1.val : ℤ) : ℤ) : ℂ)) *
          ((tensorRaw twoJ p.1 p.2)ᴴ * tensorRaw twoJ q.1 q.2).trace = 0 := by
        linear_combination hsym
      exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hne_eig)
    · have hsym := trace_conjTranspose_adCasimir (tensorRaw twoJ p.1 p.2) (tensorRaw twoJ q.1 q.2)
      rw [adCasimir_tensorRaw, adCasimir_tensorRaw, Matrix.conjTranspose_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul] at hsym
      simp only [Complex.star_def, Complex.conj_ofReal] at hsym
      have hne_eig : (((p.1.val : ℝ) * ((p.1.val : ℝ) + 1) : ℝ) : ℂ) ≠
          (((q.1.val : ℝ) * ((q.1.val : ℝ) + 1) : ℝ) : ℂ) := by
        intro heq
        have hreal : (p.1.val : ℝ) * ((p.1.val : ℝ) + 1) = (q.1.val : ℝ) * ((q.1.val : ℝ) + 1) :=
          Complex.ofReal_injective heq
        have hp_nn : (0 : ℝ) ≤ (p.1.val : ℝ) := Nat.cast_nonneg _
        have hq_nn : (0 : ℝ) ≤ (q.1.val : ℝ) := Nat.cast_nonneg _
        have heq_r : (p.1.val : ℝ) = (q.1.val : ℝ) := by nlinarith
        exact hl (Fin.ext (Nat.cast_injective heq_r))
      have hmul0 : ((((p.1.val : ℝ) * ((p.1.val : ℝ) + 1) : ℝ) : ℂ) -
            (((q.1.val : ℝ) * ((q.1.val : ℝ) + 1) : ℝ) : ℂ)) *
          ((tensorRaw twoJ p.1 p.2)ᴴ * tensorRaw twoJ q.1 q.2).trace = 0 := by
        linear_combination hsym
      exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hne_eig)

lemma tensorONB_expand (twoJ : ℕ) (X : SpinOp twoJ) :
    X = ∑ p : TensorIdx twoJ, ((tensorONB twoJ p)ᴴ * X).trace • tensorONB twoJ p := by
  have hli : LinearIndependent ℂ (tensorONB twoJ) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc q
    have h := congr_arg (fun M : SpinOp twoJ ↦ ((tensorONB twoJ q)ᴴ * M).trace) hc
    rw [Matrix.mul_zero, Matrix.trace_zero, Matrix.mul_sum, Matrix.trace_sum] at h
    have hsum : ∑ p : TensorIdx twoJ, ((tensorONB twoJ q)ᴴ * (c p • tensorONB twoJ p)).trace = c q := by
      rw [Finset.sum_eq_single q]
      · rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, tensorONB_orthonormal, if_pos rfl, mul_one]
      · intro p _ hpq
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, tensorONB_orthonormal, if_neg hpq.symm, mul_zero]
      · intro hq; exact absurd (Finset.mem_univ _) hq
    rw [hsum] at h
    exact h
  have hcard : Fintype.card (TensorIdx twoJ) = Module.finrank ℂ (SpinOp twoJ) := by
    rw [card_tensorIdx, Module.finrank_matrix, Fintype.card_fin]; ring
  let b := basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hexp := b.sum_repr X
  have hcoeff : ∀ q : TensorIdx twoJ, b.repr X q = ((tensorONB twoJ q)ᴴ * X).trace := by
    intro q
    conv_rhs => rw [← hexp]
    rw [Matrix.mul_sum, Matrix.trace_sum, Finset.sum_eq_single q]
    · simp only [b, coe_basisOfLinearIndependentOfCardEqFinrank, Matrix.mul_smul, Matrix.trace_smul,
        smul_eq_mul, tensorONB_orthonormal, if_pos rfl, mul_one]
    · intro p _ hpq
      simp only [b, coe_basisOfLinearIndependentOfCardEqFinrank, Matrix.mul_smul, Matrix.trace_smul,
        smul_eq_mul, tensorONB_orthonormal, if_neg hpq.symm, mul_zero]
    · intro hq; exact absurd (Finset.mem_univ _) hq
  conv_lhs => rw [← hexp]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [b, coe_basisOfLinearIndependentOfCardEqFinrank, hcoeff p]

end Hudson
