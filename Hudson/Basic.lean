/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import ChallengeDefs

/-!
# Basic Spin-`j` Algebra, Rotation Covariance, and Expectation Value Identities

This module establishes the foundational linear-algebraic and geometric properties used across
the formalization of *Hudson's Theorem on Compact Phase Spaces*:

1. Expectation value (`expectVal`) and rank-one projector (`rankOneProj`) identities.
2. Spin-`j` generator algebra: Hermiticity, `su(2)` commutation relations `[J_a, J_b] = i ε_{abc} J_c`,
   and the quadratic Casimir identity `J² = j(j+1) I`.
3. One-parameter rotation group `spinRot`: group law, unitarity, Rodrigues covariance
   `e^{-iθ a·J} (n·J) e^{iθ a·J} = (rot(a, θ) n) · J`, and π-rotation parity identities.
-/

open scoped Matrix ComplexConjugate BigOperators ComplexOrder
open scoped Matrix.Norms.L2Operator

namespace Hudson

/-! ### 1. Expectation Value and Rank-One Projector Identities -/

/-- Matrix-vector product on `EuclideanSpace ℂ (Fin d)`. -/
def matMulVec {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (ψ : EuclideanSpace ℂ (Fin d)) : EuclideanSpace ℂ (Fin d) :=
  WithLp.toLp 2 (fun r ↦ ∑ c, A r c * ψ c)

@[simp]
lemma matMulVec_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (ψ : EuclideanSpace ℂ (Fin d)) (r : Fin d) :
    matMulVec A ψ r = ∑ c, A r c * ψ c := rfl

lemma matMulVec_one {d : ℕ} (ψ : EuclideanSpace ℂ (Fin d)) :
    matMulVec (1 : Matrix (Fin d) (Fin d) ℂ) ψ = ψ := by
  ext r
  simp [matMulVec, Matrix.one_apply]

lemma matMulVec_mul {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ)
    (ψ : EuclideanSpace ℂ (Fin d)) :
    matMulVec (A * B) ψ = matMulVec A (matMulVec B ψ) := by
  ext r
  simp only [matMulVec_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  ring

/-- Squared Euclidean norm of `ψ : EuclideanSpace ℂ (Fin d)` as a sum of `star (ψ r) * ψ r`. -/
lemma sum_star_mul_self_eq_norm_sq {d : ℕ} (ψ : EuclideanSpace ℂ (Fin d)) :
    (∑ r : Fin d, star (ψ r) * ψ r) = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
  rw [EuclideanSpace.norm_sq_eq]
  push_cast
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma expectVal_one {d : ℕ} (ψ : EuclideanSpace ℂ (Fin d)) :
    expectVal (1 : Matrix (Fin d) (Fin d) ℂ) ψ = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
  unfold expectVal
  simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact sum_star_mul_self_eq_norm_sq ψ

lemma expectVal_one_of_norm_one {d : ℕ} {ψ : EuclideanSpace ℂ (Fin d)} (hψ : ‖ψ‖ = 1) :
    expectVal (1 : Matrix (Fin d) (Fin d) ℂ) ψ = 1 := by
  rw [expectVal_one, hψ]
  simp

lemma expectVal_add {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ)
    (ψ : EuclideanSpace ℂ (Fin d)) :
    expectVal (A + B) ψ = expectVal A ψ + expectVal B ψ := by
  unfold expectVal
  simp only [Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

lemma expectVal_smul {d : ℕ} (c : ℂ) (A : Matrix (Fin d) (Fin d) ℂ)
    (ψ : EuclideanSpace ℂ (Fin d)) :
    expectVal (c • A) ψ = c * expectVal A ψ := by
  unfold expectVal
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

lemma expectVal_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    (A : ι → Matrix (Fin d) (Fin d) ℂ) (ψ : EuclideanSpace ℂ (Fin d)) :
    expectVal (∑ i ∈ s, A i) ψ = ∑ i ∈ s, expectVal (A i) ψ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [expectVal]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, expectVal_add, ih, Finset.sum_insert ha]

lemma expectVal_conjTranspose_mul_self {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (ψ : EuclideanSpace ℂ (Fin d)) :
    expectVal (Aᴴ * A) ψ = ((‖matMulVec A ψ‖ ^ 2 : ℝ) : ℂ) := by
  rw [← sum_star_mul_self_eq_norm_sq (matMulVec A ψ)]
  have hL : expectVal (Aᴴ * A) ψ =
      ∑ r : Fin d, ∑ c : Fin d, ∑ k : Fin d, star (ψ r) * star (A k r) * A k c * ψ c := by
    unfold expectVal
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
  have hR : (∑ k : Fin d, star (matMulVec A ψ k) * matMulVec A ψ k) =
      ∑ k : Fin d, ∑ r : Fin d, ∑ c : Fin d, star (ψ r) * star (A k r) * A k c * ψ c := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [matMulVec_apply, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
  rw [hL, hR]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]

lemma expectVal_matMulVec {d : ℕ} (A U : Matrix (Fin d) (Fin d) ℂ)
    (ψ : EuclideanSpace ℂ (Fin d)) :
    expectVal A (matMulVec U ψ) = expectVal (Uᴴ * A * U) ψ := by
  have hL : expectVal A (matMulVec U ψ) =
      ∑ r : Fin d, ∑ c : Fin d, ∑ i : Fin d, ∑ k : Fin d,
        star (ψ i) * star (U r i) * A r c * U c k * ψ k := by
    unfold expectVal
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [matMulVec_apply, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hR : expectVal (Uᴴ * A * U) ψ =
      ∑ i : Fin d, ∑ k : Fin d, ∑ r : Fin d, ∑ c : Fin d,
        star (ψ i) * star (U r i) * A r c * U c k * ψ k := by
    unfold expectVal
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
  rw [hL, hR]
  conv_lhs =>
    rw [Finset.sum_comm]
    arg 2; ext c
    rw [Finset.sum_comm]
    arg 2; ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]

lemma expectVal_isReal_of_isHermitian {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (ψ : EuclideanSpace ℂ (Fin d)) :
    (expectVal A ψ).im = 0 := by
  have hconj : star (expectVal A ψ) = expectVal A ψ := by
    unfold expectVal
    simp only [star_sum, star_mul', star_star]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    have hrc : star (A c r) = A r c := by
      have := congr_fun (congr_fun hA r) c
      simpa [Matrix.conjTranspose_apply] using this
    rw [hrc]
    ring
  have him := congr_arg Complex.im hconj
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

lemma expectVal_eq_ofReal_re_of_isHermitian {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (ψ : EuclideanSpace ℂ (Fin d)) :
    expectVal A ψ = ((expectVal A ψ).re : ℂ) := by
  apply Complex.ext
  · simp
  · simp [expectVal_isReal_of_isHermitian hA ψ]

lemma trace_rankOneProj_mul {d : ℕ} (ψ : EuclideanSpace ℂ (Fin d))
    (A : Matrix (Fin d) (Fin d) ℂ) :
    (rankOneProj ψ * A).trace = expectVal A ψ := by
  unfold rankOneProj expectVal
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  ring

lemma trace_rankOneProj_mul_rankOneProj {d : ℕ} (ψ φ : EuclideanSpace ℂ (Fin d)) :
    (rankOneProj ψ * rankOneProj φ).trace =
      (∑ r : Fin d, star (ψ r) * φ r) * star (∑ r : Fin d, star (ψ r) * φ r) := by
  rw [trace_rankOneProj_mul]
  unfold expectVal rankOneProj
  simp only [Matrix.of_apply, star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  ring

lemma norm_matMulVec_of_unitary {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : Uᴴ * U = 1) (ψ : EuclideanSpace ℂ (Fin d)) :
    ‖matMulVec U ψ‖ = ‖ψ‖ := by
  have hsq : ((‖matMulVec U ψ‖ ^ 2 : ℝ) : ℂ) = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
    rw [← expectVal_conjTranspose_mul_self, hU, expectVal_one]
  have hsqR : ‖matMulVec U ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by exact_mod_cast hsq
  have h1 : 0 ≤ ‖matMulVec U ψ‖ := norm_nonneg _
  have h2 : 0 ≤ ‖ψ‖ := norm_nonneg _
  nlinarith

lemma wignerFn_rankOneProj {twoJ : ℕ} (Δ : Sphere2 → SpinOp twoJ)
    (ψ : SpinHilbert twoJ) (n : Sphere2) :
    wignerFn Δ (rankOneProj ψ) n = expectVal (Δ n) ψ :=
  trace_rankOneProj_mul ψ (Δ n)

/-! ### 2. Spin-`j` Generator Algebra -/

lemma spinJz_isHermitian (twoJ : ℕ) : (spinJz twoJ).IsHermitian := by
  ext r c
  simp only [Matrix.conjTranspose_apply, spinJz, Matrix.diagonal_apply]
  by_cases h : r = c
  · subst h; simp
  · have h' : c ≠ r := Ne.symm h
    simp [h, h']

lemma spinJm_conjTranspose (twoJ : ℕ) : (spinJm twoJ)ᴴ = spinJp twoJ := by
  simp [spinJm]

lemma spinJx_isHermitian (twoJ : ℕ) : (spinJx twoJ).IsHermitian := by
  ext r c
  simp only [Matrix.conjTranspose_apply, spinJx, spinJm, Matrix.smul_apply, Matrix.add_apply,
    smul_eq_mul, star_mul', star_add, star_star]
  have hhalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by norm_num
  rw [hhalf]
  ring

lemma spinJy_isHermitian (twoJ : ℕ) : (spinJy twoJ).IsHermitian := by
  ext r c
  simp only [Matrix.conjTranspose_apply, spinJy, spinJm, Matrix.smul_apply, Matrix.sub_apply,
    smul_eq_mul, star_mul', star_sub, star_star]
  have hcoeff : star (-Complex.I / 2 : ℂ) = Complex.I / 2 := by
    simp [div_eq_mul_inv]
  rw [hcoeff]
  ring

lemma spinDotJ_isHermitian (twoJ : ℕ) (a : Vec3) : (spinDotJ twoJ a).IsHermitian := by
  unfold spinDotJ
  rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul]
  simp only [Complex.star_def, Complex.conj_ofReal]
  rw [spinJx_isHermitian twoJ, spinJy_isHermitian twoJ, spinJz_isHermitian twoJ]

/-- Ladder commutation `[J_z, J_+] = J_+`. -/
lemma comm_spinJz_spinJp (twoJ : ℕ) :
    spinJz twoJ * spinJp twoJ - spinJp twoJ * spinJz twoJ = spinJp twoJ := by
  ext r c
  simp only [Matrix.sub_apply, spinJz, Matrix.diagonal_mul, Matrix.mul_diagonal,
    spinJp, Matrix.of_apply, spinM]
  split_ifs with h
  · have hr : (r.val : ℂ) = (c.val : ℂ) + 1 := by exact_mod_cast h
    push_cast
    rw [hr]
    ring
  · ring

/-- Ladder commutation `[J_z, J_-] = -J_-`. -/
lemma comm_spinJz_spinJm (twoJ : ℕ) :
    spinJz twoJ * spinJm twoJ - spinJm twoJ * spinJz twoJ = -spinJm twoJ := by
  have h := congr_arg Matrix.conjTranspose (comm_spinJz_spinJp twoJ)
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    spinJz_isHermitian twoJ] at h
  have h' : spinJm twoJ * spinJz twoJ - spinJz twoJ * spinJm twoJ = spinJm twoJ := by
    simpa [spinJm] using h
  rw [← neg_sub, h']

/-- Entrywise formula for `J_+ J_-`. -/
lemma spinJp_mul_spinJm (twoJ : ℕ) :
    spinJp twoJ * spinJm twoJ =
      Matrix.diagonal (fun k : Fin (twoJ + 1) ↦
        (((twoJ + 1 - k.val) * k.val : ℕ) : ℂ)) := by
  ext r c
  simp only [Matrix.mul_apply, spinJp, spinJm, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.diagonal_apply]
  by_cases hrc : r = c
  · subst hrc
    simp only [↓reduceIte]
    by_cases hr0 : r.val = 0
    · rw [hr0, Nat.mul_zero, Nat.cast_zero]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have : r.val ≠ k.val + 1 := by omega
      simp [this]
    · have hklt : r.val - 1 < twoJ + 1 := by omega
      let k0 : Fin (twoJ + 1) := ⟨r.val - 1, hklt⟩
      rw [Finset.sum_eq_single k0]
      · have h1 : r.val = k0.val + 1 := by dsimp [k0]; omega
        simp only [h1, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) _)]
        have h2 : twoJ - k0.val = twoJ + 1 - (k0.val + 1) := by omega
        rw [h2]
        norm_cast
      · intro k _ hk
        have hne : r.val ≠ k.val + 1 := by
          intro heq
          apply hk
          ext
          dsimp [k0]
          omega
        simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ k0) hmem
  · simp only [hrc, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases h1 : r.val = k.val + 1
    · have h2 : c.val ≠ k.val + 1 := by
        intro heq; apply hrc; ext; omega
      simp [h1, h2]
    · simp [h1]

/-- Entrywise formula for `J_- J_+`. -/
lemma spinJm_mul_spinJp (twoJ : ℕ) :
    spinJm twoJ * spinJp twoJ =
      Matrix.diagonal (fun k : Fin (twoJ + 1) ↦
        (((twoJ - k.val) * (k.val + 1) : ℕ) : ℂ)) := by
  ext r c
  simp only [Matrix.mul_apply, spinJp, spinJm, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.diagonal_apply]
  by_cases hrc : r = c
  · subst hrc
    simp only [↓reduceIte]
    by_cases hrmax : r.val = twoJ
    · rw [hrmax, Nat.sub_self, Nat.zero_mul, Nat.cast_zero]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have : k.val ≠ r.val + 1 := by omega
      simp [this]
    · have hklt : r.val + 1 < twoJ + 1 := by omega
      let k0 : Fin (twoJ + 1) := ⟨r.val + 1, hklt⟩
      rw [Finset.sum_eq_single k0]
      · have h1 : k0.val = r.val + 1 := rfl
        simp only [h1, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) _)]
        norm_cast
      · intro k _ hk
        have hne : k.val ≠ r.val + 1 := by
          intro heq; apply hk; ext; exact heq
        simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ k0) hmem
  · simp only [hrc, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hval : r.val ≠ c.val := fun h ↦ hrc (Fin.ext h)
    by_cases h1 : k.val = r.val + 1
    · have h2 : k.val ≠ c.val + 1 := by omega
      simp [h1, h2]
    · simp [h1]

/-- Ladder commutation `[J_+, J_-] = 2 J_z`. -/
lemma comm_spinJp_spinJm (twoJ : ℕ) :
    spinJp twoJ * spinJm twoJ - spinJm twoJ * spinJp twoJ = (2 : ℂ) • spinJz twoJ := by
  rw [spinJp_mul_spinJm, spinJm_mul_spinJp]
  ext r c
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, spinJz, Matrix.diagonal_apply,
    spinM]
  split_ifs with h
  · subst h
    have hle1 : r.val ≤ twoJ + 1 := by omega
    have hle2 : r.val ≤ twoJ := by omega
    push_cast [Nat.cast_sub hle1, Nat.cast_sub hle2]
    ring
  · ring

/-- `[J_x, J_y] = i J_z`. -/
lemma comm_spinJx_spinJy (twoJ : ℕ) :
    spinJx twoJ * spinJy twoJ - spinJy twoJ * spinJx twoJ = Complex.I • spinJz twoJ := by
  have hpm := comm_spinJp_spinJm twoJ
  unfold spinJx spinJy
  have h1 : ((1 / 2 : ℂ) • (spinJp twoJ + spinJm twoJ)) *
      ((-Complex.I / 2) • (spinJp twoJ - spinJm twoJ)) -
      ((-Complex.I / 2) • (spinJp twoJ - spinJm twoJ)) *
      ((1 / 2 : ℂ) • (spinJp twoJ + spinJm twoJ)) =
      (Complex.I / 2) • (spinJp twoJ * spinJm twoJ - spinJm twoJ * spinJp twoJ) := by
    ext r c
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.add_apply,
      smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [h1, hpm, smul_smul]
  norm_num

/-- `[J_y, J_z] = i J_x`. -/
lemma comm_spinJy_spinJz (twoJ : ℕ) :
    spinJy twoJ * spinJz twoJ - spinJz twoJ * spinJy twoJ = Complex.I • spinJx twoJ := by
  have hp := comm_spinJz_spinJp twoJ
  have hm := comm_spinJz_spinJm twoJ
  unfold spinJx spinJy
  ext r c
  have hpr := congr_fun (congr_fun hp r) c
  have hmr := congr_fun (congr_fun hm r) c
  simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.mul_apply, smul_eq_mul] at hpr hmr ⊢
  have hsum :
      ∑ k : Fin (twoJ + 1),
          (-Complex.I / 2 * (spinJp twoJ r k - spinJm twoJ r k)) * spinJz twoJ k c -
        ∑ k : Fin (twoJ + 1),
          spinJz twoJ r k * (-Complex.I / 2 * (spinJp twoJ k c - spinJm twoJ k c)) =
      (Complex.I / 2) *
        ((∑ k, spinJz twoJ r k * spinJp twoJ k c - ∑ k, spinJp twoJ r k * spinJz twoJ k c) -
         (∑ k, spinJz twoJ r k * spinJm twoJ k c - ∑ k, spinJm twoJ r k * spinJz twoJ k c)) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hsum, hpr, hmr]
  ring

/-- `[J_z, J_x] = i J_y`. -/
lemma comm_spinJz_spinJx (twoJ : ℕ) :
    spinJz twoJ * spinJx twoJ - spinJx twoJ * spinJz twoJ = Complex.I • spinJy twoJ := by
  have hp := comm_spinJz_spinJp twoJ
  have hm := comm_spinJz_spinJm twoJ
  unfold spinJx spinJy
  ext r c
  have hpr := congr_fun (congr_fun hp r) c
  have hmr := congr_fun (congr_fun hm r) c
  simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.mul_apply, smul_eq_mul] at hpr hmr ⊢
  have hsum :
      ∑ k : Fin (twoJ + 1),
          spinJz twoJ r k * (1 / 2 * (spinJp twoJ k c + spinJm twoJ k c)) -
        ∑ k : Fin (twoJ + 1),
          (1 / 2 * (spinJp twoJ r k + spinJm twoJ r k)) * spinJz twoJ k c =
      (1 / 2 : ℂ) *
        ((∑ k, spinJz twoJ r k * spinJp twoJ k c - ∑ k, spinJp twoJ r k * spinJz twoJ k c) +
         (∑ k, spinJz twoJ r k * spinJm twoJ k c - ∑ k, spinJm twoJ r k * spinJz twoJ k c)) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hsum, hpr, hmr]
  have hI : Complex.I * (-Complex.I / 2) = (1 / 2 : ℂ) := by
    calc Complex.I * (-Complex.I / 2) = -(Complex.I * Complex.I) / 2 := by ring
      _ = -(-1) / 2 := by rw [Complex.I_mul_I]
      _ = 1 / 2 := by ring
  calc (1 / 2 : ℂ) * (spinJp twoJ r c + -spinJm twoJ r c)
      = (1 / 2 : ℂ) * (spinJp twoJ r c - spinJm twoJ r c) := by ring
    _ = Complex.I * (-Complex.I / 2) * (spinJp twoJ r c - spinJm twoJ r c) := by rw [hI]
    _ = Complex.I * (-Complex.I / 2 * (spinJp twoJ r c - spinJm twoJ r c)) := by ring

/-- General directional commutator `[a · J, b · J] = i (a × b) · J`. -/
lemma comm_spinDotJ (twoJ : ℕ) (a b : Vec3) :
    spinDotJ twoJ a * spinDotJ twoJ b - spinDotJ twoJ b * spinDotJ twoJ a =
      Complex.I • spinDotJ twoJ (cross3 a b) := by
  have hxy := comm_spinJx_spinJy twoJ
  have hyz := comm_spinJy_spinJz twoJ
  have hzx := comm_spinJz_spinJx twoJ
  unfold spinDotJ cross3 mkVec3
  ext r c
  have hxy' := congr_fun (congr_fun hxy r) c
  have hyz' := congr_fun (congr_fun hyz r) c
  have hzx' := congr_fun (congr_fun hzx r) c
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
    smul_eq_mul] at hxy' hyz' hzx' ⊢
  change
    ∑ k, ((a 0 : ℂ) * spinJx twoJ r k + (a 1 : ℂ) * spinJy twoJ r k + (a 2 : ℂ) * spinJz twoJ r k) *
         ((b 0 : ℂ) * spinJx twoJ k c + (b 1 : ℂ) * spinJy twoJ k c + (b 2 : ℂ) * spinJz twoJ k c) -
    ∑ k, ((b 0 : ℂ) * spinJx twoJ r k + (b 1 : ℂ) * spinJy twoJ r k + (b 2 : ℂ) * spinJz twoJ r k) *
         ((a 0 : ℂ) * spinJx twoJ k c + (a 1 : ℂ) * spinJy twoJ k c + (a 2 : ℂ) * spinJz twoJ k c) =
    Complex.I * ((((a 1 * b 2 - a 2 * b 1 : ℝ) : ℂ) * spinJx twoJ r c +
                  ((a 2 * b 0 - a 0 * b 2 : ℝ) : ℂ) * spinJy twoJ r c) +
                  ((a 0 * b 1 - a 1 * b 0 : ℝ) : ℂ) * spinJz twoJ r c)
  have hexpand :
      ∑ k, ((a 0 : ℂ) * spinJx twoJ r k + (a 1 : ℂ) * spinJy twoJ r k + (a 2 : ℂ) * spinJz twoJ r k) *
           ((b 0 : ℂ) * spinJx twoJ k c + (b 1 : ℂ) * spinJy twoJ k c + (b 2 : ℂ) * spinJz twoJ k c) -
      ∑ k, ((b 0 : ℂ) * spinJx twoJ r k + (b 1 : ℂ) * spinJy twoJ r k + (b 2 : ℂ) * spinJz twoJ r k) *
           ((a 0 : ℂ) * spinJx twoJ k c + (a 1 : ℂ) * spinJy twoJ k c + (a 2 : ℂ) * spinJz twoJ k c) =
      ((a 0 : ℂ) * (b 1 : ℂ) - (a 1 : ℂ) * (b 0 : ℂ)) *
        (∑ k, spinJx twoJ r k * spinJy twoJ k c - ∑ k, spinJy twoJ r k * spinJx twoJ k c) +
      ((a 1 : ℂ) * (b 2 : ℂ) - (a 2 : ℂ) * (b 1 : ℂ)) *
        (∑ k, spinJy twoJ r k * spinJz twoJ k c - ∑ k, spinJz twoJ r k * spinJy twoJ k c) +
      ((a 2 : ℂ) * (b 0 : ℂ) - (a 0 : ℂ) * (b 2 : ℂ)) *
        (∑ k, spinJz twoJ r k * spinJx twoJ k c - ∑ k, spinJx twoJ r k * spinJz twoJ k c) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hexpand, hxy', hyz', hzx']
  push_cast
  ring

/-- Quadratic Casimir identity `J_x² + J_y² + J_z² = j(j+1) I`. -/
lemma spin_casimir (twoJ : ℕ) :
    spinJx twoJ * spinJx twoJ + spinJy twoJ * spinJy twoJ + spinJz twoJ * spinJz twoJ =
      (((twoJ : ℂ) / 2) * ((twoJ : ℂ) / 2 + 1)) • (1 : SpinOp twoJ) := by
  have hxy : spinJx twoJ * spinJx twoJ + spinJy twoJ * spinJy twoJ =
      (1 / 2 : ℂ) • (spinJp twoJ * spinJm twoJ + spinJm twoJ * spinJp twoJ) := by
    unfold spinJx spinJy
    ext r c
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.sub_apply,
      smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hI2 : (-Complex.I / 2 : ℂ) * (-Complex.I / 2) = -(1 / 4 : ℂ) := by
      calc (-Complex.I / 2 : ℂ) * (-Complex.I / 2) = (Complex.I * Complex.I) / 4 := by ring
        _ = (-1) / 4 := by rw [Complex.I_mul_I]
        _ = -(1 / 4 : ℂ) := by ring
    calc (1 / 2 : ℂ) * (spinJp twoJ r k + spinJm twoJ r k) *
            ((1 / 2 : ℂ) * (spinJp twoJ k c + spinJm twoJ k c)) +
          -Complex.I / 2 * (spinJp twoJ r k - spinJm twoJ r k) *
            (-Complex.I / 2 * (spinJp twoJ k c - spinJm twoJ k c))
        = (1 / 4 : ℂ) * (spinJp twoJ r k + spinJm twoJ r k) * (spinJp twoJ k c + spinJm twoJ k c) +
          ((-Complex.I / 2) * (-Complex.I / 2)) *
            (spinJp twoJ r k - spinJm twoJ r k) * (spinJp twoJ k c - spinJm twoJ k c) := by ring
      _ = (1 / 4 : ℂ) * (spinJp twoJ r k + spinJm twoJ r k) * (spinJp twoJ k c + spinJm twoJ k c) +
          (-(1 / 4 : ℂ)) *
            (spinJp twoJ r k - spinJm twoJ r k) * (spinJp twoJ k c - spinJm twoJ k c) := by
          rw [hI2]
      _ = (1 / 2 : ℂ) * (spinJp twoJ r k * spinJm twoJ k c +
            spinJm twoJ r k * spinJp twoJ k c) := by ring
  rw [hxy, spinJp_mul_spinJm, spinJm_mul_spinJp]
  ext r c
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, spinJz, Matrix.diagonal_mul,
    Matrix.diagonal_apply, Matrix.one_apply, spinM]
  split_ifs with h
  · subst h
    have hle1 : r.val ≤ twoJ + 1 := by omega
    have hle2 : r.val ≤ twoJ := by omega
    push_cast [Nat.cast_sub hle1, Nat.cast_sub hle2]
    ring
  · ring

/-! ### 3. Rotation Group `spinRot`, Unitarity, and Rodrigues Covariance -/

lemma spinRot_zero (twoJ : ℕ) (a : Vec3) : spinRot twoJ a 0 = 1 := by
  simp [spinRot]

lemma spinRot_add (twoJ : ℕ) (a : Vec3) (θ₁ θ₂ : ℝ) :
    spinRot twoJ a (θ₁ + θ₂) = spinRot twoJ a θ₁ * spinRot twoJ a θ₂ := by
  unfold spinRot
  have hsmul : (-Complex.I * ((θ₁ + θ₂ : ℝ) : ℂ)) • spinDotJ twoJ a =
      (-Complex.I * (θ₁ : ℂ)) • spinDotJ twoJ a + (-Complex.I * (θ₂ : ℂ)) • spinDotJ twoJ a := by
    rw [← add_smul]
    congr 1
    push_cast
    ring
  rw [hsmul]
  apply NormedSpace.exp_add_of_commute (𝕜 := ℂ)
  simp [Commute, SemiconjBy, smul_mul_assoc, mul_smul_comm]

lemma spinRot_conjTranspose (twoJ : ℕ) (a : Vec3) (θ : ℝ) :
    (spinRot twoJ a θ)ᴴ = spinRot twoJ a (-θ) := by
  unfold spinRot
  have hstar : star ((-Complex.I * (θ : ℂ)) • spinDotJ twoJ a) =
      (-Complex.I * ((-θ : ℝ) : ℂ)) • spinDotJ twoJ a := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul, spinDotJ_isHermitian twoJ]
    congr 1
    simp [Complex.star_def]
  rw [← Matrix.star_eq_conjTranspose, ← hstar]
  rw [NormedSpace.exp_eq_tsum (𝕜 := ℂ), NormedSpace.exp_eq_tsum (𝕜 := ℂ)]
  rw [star_tsum]
  refine tsum_congr fun n ↦ ?_
  simp [star_smul, star_pow]

lemma spinRot_mul_conjTranspose (twoJ : ℕ) (a : Vec3) (θ : ℝ) :
    spinRot twoJ a θ * (spinRot twoJ a θ)ᴴ = 1 := by
  rw [spinRot_conjTranspose, ← spinRot_add, add_neg_cancel, spinRot_zero]

lemma spinRot_conjTranspose_mul (twoJ : ℕ) (a : Vec3) (θ : ℝ) :
    (spinRot twoJ a θ)ᴴ * spinRot twoJ a θ = 1 := by
  rw [spinRot_conjTranspose, ← spinRot_add, neg_add_cancel, spinRot_zero]

lemma hasDerivAt_spinRot (twoJ : ℕ) (a : Vec3) (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ spinRot twoJ a t)
      ((-Complex.I • spinDotJ twoJ a) * spinRot twoJ a θ) θ := by
  have h1 : ∀ t : ℝ, spinRot twoJ a t =
      NormedSpace.exp (t • ((-Complex.I) • spinDotJ twoJ a)) := by
    intro t
    unfold spinRot
    congr 1
    ext r c
    simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
    ring
  simp_rw [h1]
  have h2 := hasDerivAt_exp_smul_const ((-Complex.I) • spinDotJ twoJ a) θ
  have hcomm : NormedSpace.exp (θ • (-Complex.I • spinDotJ twoJ a)) *
      (-Complex.I • spinDotJ twoJ a) =
      (-Complex.I • spinDotJ twoJ a) * NormedSpace.exp (θ • (-Complex.I • spinDotJ twoJ a)) := by
    symm
    exact (NormedSpace.exp_commute (𝕜 := ℂ) (Commute.refl _)).eq
  simpa [hcomm] using h2

lemma hasDerivAt_spinRot_neg (twoJ : ℕ) (a : Vec3) (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ spinRot twoJ a (-t))
      (spinRot twoJ a (-θ) * (Complex.I • spinDotJ twoJ a)) θ := by
  have h1 := HasDerivAt.comp θ (hasDerivAt_spinRot twoJ a (-θ)) (hasDerivAt_neg θ)
  have hcomm : (-1 : ℝ) • ((-Complex.I • spinDotJ twoJ a) * spinRot twoJ a (-θ)) =
      spinRot twoJ a (-θ) * (Complex.I • spinDotJ twoJ a) := by
    have hcomm0 : Commute (-Complex.I • spinDotJ twoJ a) (spinRot twoJ a (-θ)) := by
      unfold spinRot
      apply NormedSpace.exp_commute (𝕜 := ℂ)
      simp [Commute, SemiconjBy, smul_mul_assoc, mul_smul_comm]
    rw [hcomm0.eq]
    ext r c
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  simpa [Function.comp_def, hcomm] using h1

lemma cross3_rodriguesVec (a : Sphere2) (θ : ℝ) (n : Vec3) :
    cross3 a.1 (rodriguesVec a θ n) =
      (-Real.sin θ) • n + Real.cos θ • cross3 a.1 n + (Real.sin θ * dot3 a.1 n) • a.1 := by
  have ha : a.1 0 ^ 2 + a.1 1 ^ 2 + a.1 2 ^ 2 = 1 := by
    have := norm_sq_vec3 a.1
    rw [a.2, one_pow] at this
    exact this.symm
  ext i
  fin_cases i
  · simp only [cross3, rodriguesVec, dot3, mkVec3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Fin.zero_eta, Matrix.cons_val_zero]
    have hring :
        a.1 1 * (Real.cos θ * n 2 + Real.sin θ * (a.1 0 * n 1 - a.1 1 * n 0) +
          (1 - Real.cos θ) * (a.1 0 * n 0 + a.1 1 * n 1 + a.1 2 * n 2) * a.1 2) -
        a.1 2 * (Real.cos θ * n 1 + Real.sin θ * (a.1 2 * n 0 - a.1 0 * n 2) +
          (1 - Real.cos θ) * (a.1 0 * n 0 + a.1 1 * n 1 + a.1 2 * n 2) * a.1 1) =
        (-Real.sin θ * n 0 + Real.cos θ * (a.1 1 * n 2 - a.1 2 * n 1) +
          Real.sin θ * (a.1 0 * n 0 + a.1 1 * n 1 + a.1 2 * n 2) * a.1 0) -
        (a.1 0 ^ 2 + a.1 1 ^ 2 + a.1 2 ^ 2 - 1) * (Real.sin θ * n 0) := by ring
    change a.1 1 * _ - a.1 2 * _ = _
    rw [hring, ha]; ring
  · simp only [cross3, rodriguesVec, dot3, mkVec3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Fin.mk_one, Matrix.cons_val_one]
    have hring :
        a.1 2 * (Real.cos θ * n 0 + Real.sin θ * (a.1 1 * n 2 - a.1 2 * n 1) +
          (1 - Real.cos θ) * (a.1 0 * n 0 + a.1 1 * n 1 + a.1 2 * n 2) * a.1 0) -
        a.1 0 * (Real.cos θ * n 2 + Real.sin θ * (a.1 0 * n 1 - a.1 1 * n 0) +
          (1 - Real.cos θ) * (a.1 0 * n 0 + a.1 1 * n 1 + a.1 2 * n 2) * a.1 2) =
        (-Real.sin θ * n 1 + Real.cos θ * (a.1 2 * n 0 - a.1 0 * n 2) +
          Real.sin θ * (a.1 0 * n 0 + a.1 1 * n 1 + a.1 2 * n 2) * a.1 1) -
        (a.1 0 ^ 2 + a.1 1 ^ 2 + a.1 2 ^ 2 - 1) * (Real.sin θ * n 1) := by ring
    change a.1 2 * _ - a.1 0 * _ = _
    rw [hring, ha]; ring
  · simp only [cross3, rodriguesVec, dot3, mkVec3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Fin.reduceFinMk, Matrix.cons_val]
    have hring :
        a.1 0 * (Real.cos θ * n 1 + Real.sin θ * (a.1 2 * n 0 - a.1 0 * n 2) +
          (1 - Real.cos θ) * (a.1 0 * n 0 + a.1 1 * n 1 + a.1 2 * n 2) * a.1 1) -
        a.1 1 * (Real.cos θ * n 0 + Real.sin θ * (a.1 1 * n 2 - a.1 2 * n 1) +
          (1 - Real.cos θ) * (a.1 0 * n 0 + a.1 1 * n 1 + a.1 2 * n 2) * a.1 0) =
        (-Real.sin θ * n 2 + Real.cos θ * (a.1 0 * n 1 - a.1 1 * n 0) +
          Real.sin θ * (a.1 0 * n 0 + a.1 1 * n 1 + a.1 2 * n 2) * a.1 2) -
        (a.1 0 ^ 2 + a.1 1 ^ 2 + a.1 2 ^ 2 - 1) * (Real.sin θ * n 2) := by ring
    change a.1 0 * _ - a.1 1 * _ = _
    rw [hring, ha]; ring

/-- Rodrigues covariance of directional spin operators:
`e^{-iθ (a·J)} (n·J) e^{iθ (a·J)} = (rot(a, θ) n) · J`. -/
lemma spinRot_conj_spinDotJ (twoJ : ℕ) (a : Sphere2) (θ : ℝ) (n : Vec3) :
    spinRot twoJ a.1 θ * spinDotJ twoJ n * (spinRot twoJ a.1 θ)ᴴ =
      spinDotJ twoJ (rodriguesVec a θ n) := by
  let G : ℝ → SpinOp twoJ := fun t ↦ spinDotJ twoJ (rodriguesVec a t n)
  let H : ℝ → SpinOp twoJ := fun t ↦ spinRot twoJ a.1 (-t) * G t * spinRot twoJ a.1 t
  have hG_deriv : ∀ t : ℝ, HasDerivAt G (spinDotJ twoJ (cross3 a.1 (rodriguesVec a t n))) t := by
    intro t
    have hEq : G = fun s : ℝ ↦
        (Real.cos s) • spinDotJ twoJ n +
        (Real.sin s) • spinDotJ twoJ (cross3 a.1 n) +
        ((1 - Real.cos s) * dot3 a.1 n) • spinDotJ twoJ a.1 := by
      funext s
      unfold G spinDotJ rodriguesVec
      ext r c
      simp only [Matrix.add_apply, Matrix.smul_apply, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, Complex.real_smul]
      push_cast
      ring
    rw [hEq]
    have h1mc : HasDerivAt (fun s : ℝ ↦ (1 - Real.cos s) * dot3 a.1 n)
        (Real.sin t * dot3 a.1 n) t := by
      simpa using ((hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t)).mul_const (dot3 a.1 n)
    have htot := (((Real.hasDerivAt_cos t).smul_const (spinDotJ twoJ n)).add
      ((Real.hasDerivAt_sin t).smul_const (spinDotJ twoJ (cross3 a.1 n)))).add
      (h1mc.smul_const (spinDotJ twoJ a.1))
    convert htot using 1
    rw [cross3_rodriguesVec]
    unfold spinDotJ
    ext r c
    simp only [Matrix.add_apply, Matrix.smul_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, Complex.real_smul]
    push_cast
    ring
  have hH_deriv : ∀ t : ℝ, HasDerivAt H 0 t := by
    intro t
    have h1 := ((hasDerivAt_spinRot_neg twoJ a.1 t).mul (hG_deriv t)).mul
      (hasDerivAt_spinRot twoJ a.1 t)
    convert h1 using 1
    have hcomm := comm_spinDotJ twoJ a.1 (rodriguesVec a t n)
    have hzero : Complex.I • spinDotJ twoJ a.1 * G t +
        spinDotJ twoJ (cross3 a.1 (rodriguesVec a t n)) +
        G t * (-Complex.I • spinDotJ twoJ a.1) = 0 := by
      have h1' : Complex.I • spinDotJ twoJ a.1 * G t +
          G t * (-Complex.I • spinDotJ twoJ a.1) =
          Complex.I • (spinDotJ twoJ a.1 * G t - G t * spinDotJ twoJ a.1) := by
        ext r c
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
          smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      calc Complex.I • spinDotJ twoJ a.1 * G t +
            spinDotJ twoJ (cross3 a.1 (rodriguesVec a t n)) +
            G t * (-Complex.I • spinDotJ twoJ a.1)
          = (Complex.I • spinDotJ twoJ a.1 * G t + G t * (-Complex.I • spinDotJ twoJ a.1)) +
              spinDotJ twoJ (cross3 a.1 (rodriguesVec a t n)) := by abel
        _ = Complex.I • (spinDotJ twoJ a.1 * G t - G t * spinDotJ twoJ a.1) +
              spinDotJ twoJ (cross3 a.1 (rodriguesVec a t n)) := by rw [h1']
        _ = Complex.I • (Complex.I • spinDotJ twoJ (cross3 a.1 (rodriguesVec a t n))) +
              spinDotJ twoJ (cross3 a.1 (rodriguesVec a t n)) := by rw [hcomm]
        _ = 0 := by
          rw [smul_smul, Complex.I_mul_I, neg_one_smul, neg_add_cancel]
    calc (0 : SpinOp twoJ)
        = spinRot twoJ a.1 (-t) *
            (Complex.I • spinDotJ twoJ a.1 * G t +
              spinDotJ twoJ (cross3 a.1 (rodriguesVec a t n)) +
              G t * (-Complex.I • spinDotJ twoJ a.1)) *
            spinRot twoJ a.1 t := by rw [hzero, Matrix.mul_zero, Matrix.zero_mul]
      _ = (spinRot twoJ a.1 (-t) * (Complex.I • spinDotJ twoJ a.1) * G t +
            spinRot twoJ a.1 (-t) * spinDotJ twoJ (cross3 a.1 (rodriguesVec a t n))) *
            spinRot twoJ a.1 t +
          spinRot twoJ a.1 (-t) * G t *
            (-Complex.I • spinDotJ twoJ a.1 * spinRot twoJ a.1 t) := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  have hconst : H θ = H 0 := is_const_of_deriv_eq_zero (fun t ↦ (hH_deriv t).differentiableAt)
    (fun t ↦ (hH_deriv t).deriv) θ 0
  have hH0 : H 0 = spinDotJ twoJ n := by
    simp [H, G, spinRot_zero, rodriguesVec]
  rw [hH0] at hconst
  calc spinRot twoJ a.1 θ * spinDotJ twoJ n * (spinRot twoJ a.1 θ)ᴴ
      = spinRot twoJ a.1 θ * H θ * spinRot twoJ a.1 (-θ) := by
          rw [hconst, spinRot_conjTranspose]
    _ = (spinRot twoJ a.1 θ * spinRot twoJ a.1 (-θ)) * G θ *
          (spinRot twoJ a.1 θ * spinRot twoJ a.1 (-θ)) := by
          simp only [H, Matrix.mul_assoc]
    _ = G θ := by
      rw [← spinRot_add, add_neg_cancel, spinRot_zero, Matrix.one_mul, Matrix.mul_one]

/-- Standard basis unit vector `e_z` on `S²`. -/
noncomputable def ezS2 : Sphere2 :=
  ⟨mkVec3 0 0 1, by
    have hsq : ‖mkVec3 0 0 1‖ ^ 2 = 1 := by rw [norm_sq_vec3]; norm_num [mkVec3]
    nlinarith [norm_nonneg (mkVec3 0 0 1)]⟩

/-- `2π`-rotation about the `z`-axis equals `(-1)^{2j} I`. -/
lemma spinRot_ez_two_pi (twoJ : ℕ) :
    spinRot twoJ ezS2.1 (2 * Real.pi) = ((-1 : ℂ) ^ twoJ) • (1 : SpinOp twoJ) := by
  unfold spinRot
  have hdiag : (-Complex.I * ((2 * Real.pi : ℝ) : ℂ)) • spinDotJ twoJ ezS2.1 =
      Matrix.diagonal (fun k : Fin (twoJ + 1) ↦
        (-Complex.I * ((2 * Real.pi : ℝ) : ℂ)) * (spinM twoJ k : ℂ)) := by
    ext r c
    simp only [spinDotJ, ezS2, mkVec3, Matrix.smul_apply, Matrix.add_apply, spinJz,
      Matrix.diagonal_apply, smul_eq_mul]
    split_ifs <;> simp
  rw [hdiag, Matrix.exp_diagonal]
  ext r c
  simp only [Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs with h
  · subst h
    simp only [mul_one, Pi.exp_apply, Complex.exp_eq_exp_ℂ, spinM]
    have hexp : (-Complex.I * ((2 * Real.pi : ℝ) : ℂ)) * (((r.val : ℝ) - (twoJ : ℝ) / 2 : ℝ) : ℂ) =
        ((twoJ : ℂ) * Real.pi * Complex.I) - (2 * (r.val : ℂ) * Real.pi * Complex.I) := by
      push_cast; ring
    rw [hexp, Complex.exp_sub]
    have h1 : Complex.exp ((twoJ : ℂ) * Real.pi * Complex.I) = (-1 : ℂ) ^ twoJ := by
      rw [show (twoJ : ℂ) * Real.pi * Complex.I = (twoJ : ℂ) * (Real.pi * Complex.I) by ring,
        Complex.exp_nat_mul, Complex.exp_pi_mul_I]
    have h2 : Complex.exp (2 * (r.val : ℂ) * Real.pi * Complex.I) = 1 := by
      rw [show 2 * (r.val : ℂ) * Real.pi * Complex.I = (r.val : ℂ) * (2 * Real.pi * Complex.I) by ring,
        Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
    rw [h1, h2, div_one]
  · simp

/-- Every unit vector `a ∈ S²` is the Rodrigues image of `e_z`. -/
lemma exists_rodrigues_ez_eq (a : Sphere2) :
    ∃ (b : Sphere2) (θ : ℝ), rodriguesVec b θ ezS2.1 = a.1 := by
  by_cases hz : a.1 2 = 1
  · refine ⟨ezS2, 0, ?_⟩
    have ha : a.1 0 ^ 2 + a.1 1 ^ 2 + a.1 2 ^ 2 = 1 := by
      have := norm_sq_vec3 a.1; rw [a.2, one_pow] at this; exact this.symm
    have h0 : a.1 0 = 0 := by nlinarith
    have h1 : a.1 1 = 0 := by nlinarith
    ext i; fin_cases i <;> simp [rodriguesVec, ezS2, mkVec3, h0, h1, hz]
  · by_cases hzm : a.1 2 = -1
    · let ex : Sphere2 := ⟨mkVec3 1 0 0, by
        have hsq : ‖mkVec3 1 0 0‖ ^ 2 = 1 := by rw [norm_sq_vec3]; norm_num [mkVec3]
        nlinarith [norm_nonneg (mkVec3 1 0 0)]⟩
      refine ⟨ex, Real.pi, ?_⟩
      have ha : a.1 0 ^ 2 + a.1 1 ^ 2 + a.1 2 ^ 2 = 1 := by
        have := norm_sq_vec3 a.1; rw [a.2, one_pow] at this; exact this.symm
      have h0 : a.1 0 = 0 := by nlinarith
      have h1 : a.1 1 = 0 := by nlinarith
      ext i; fin_cases i <;>
        simp [rodriguesVec, cross3, dot3, ex, ezS2, mkVec3, h0, h1, hzm]
    · have ha : a.1 0 ^ 2 + a.1 1 ^ 2 + a.1 2 ^ 2 = 1 := by
        have := norm_sq_vec3 a.1; rw [a.2, one_pow] at this; exact this.symm
      have hne : a.1 2 ^ 2 ≠ 1 := by
        intro hsq
        have hfac : (a.1 2 - 1) * (a.1 2 + 1) = 0 := by linarith
        rcases mul_eq_zero.mp hfac with h1 | h2
        · exact hz (by linarith)
        · exact hzm (by linarith)
      have hxy_pos : 0 < a.1 0 ^ 2 + a.1 1 ^ 2 := by
        have hle : a.1 2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (a.1 0), sq_nonneg (a.1 1)]
        have hlt : a.1 2 ^ 2 < 1 := lt_of_le_of_ne hle hne
        linarith
      set r := Real.sqrt (a.1 0 ^ 2 + a.1 1 ^ 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hxy_pos
      have hr_sq : r ^ 2 = a.1 0 ^ 2 + a.1 1 ^ 2 := Real.sq_sqrt hxy_pos.le
      let b : Sphere2 := ⟨mkVec3 (-a.1 1 / r) (a.1 0 / r) 0, by
        have hsq : ‖mkVec3 (-a.1 1 / r) (a.1 0 / r) 0‖ ^ 2 = 1 := by
          rw [norm_sq_vec3]; simp only [mkVec3]
          change (-a.1 1 / r) ^ 2 + (a.1 0 / r) ^ 2 + 0 ^ 2 = 1
          field_simp [hr_pos.ne']
          linarith [hr_sq]
        nlinarith [norm_nonneg (mkVec3 (-a.1 1 / r) (a.1 0 / r) 0)]⟩
      refine ⟨b, Real.arccos (a.1 2), ?_⟩
      have ha2_le : a.1 2 ≤ 1 := by nlinarith
      have ha2_ge : -1 ≤ a.1 2 := by nlinarith
      have hcos : Real.cos (Real.arccos (a.1 2)) = a.1 2 := Real.cos_arccos ha2_ge ha2_le
      have hsin : Real.sin (Real.arccos (a.1 2)) = r := by
        rw [Real.sin_arccos]
        congr 1; linarith
      ext i
      fin_cases i
      · simp only [rodriguesVec, cross3, dot3, b, ezS2, mkVec3, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, hcos, hsin]
        change a.1 2 * 0 + r * (a.1 0 / r * 1 - 0 * 0) +
          (1 - a.1 2) * (-a.1 1 / r * 0 + a.1 0 / r * 0 + 0 * 1) * (-a.1 1 / r) = a.1 0
        field_simp [hr_pos.ne']
        ring
      · simp only [rodriguesVec, cross3, dot3, b, ezS2, mkVec3, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, hcos, hsin]
        change a.1 2 * 0 + r * (0 * 0 - (-a.1 1 / r) * 1) +
          (1 - a.1 2) * (-a.1 1 / r * 0 + a.1 0 / r * 0 + 0 * 1) * (a.1 0 / r) = a.1 1
        field_simp [hr_pos.ne']
        ring
      · simp only [rodriguesVec, cross3, dot3, b, ezS2, mkVec3, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, hcos, hsin]
        change a.1 2 * 1 + r * ((-a.1 1 / r) * 0 - a.1 0 / r * 0) +
          (1 - a.1 2) * (-a.1 1 / r * 0 + a.1 0 / r * 0 + 0 * 1) * 0 = a.1 2
        ring

/-- `2π`-rotation about any unit axis `a ∈ S²` equals `(-1)^{2j} I`. -/
lemma spinRot_two_pi (twoJ : ℕ) (a : Sphere2) :
    spinRot twoJ a.1 (2 * Real.pi) = ((-1 : ℂ) ^ twoJ) • (1 : SpinOp twoJ) := by
  obtain ⟨b, θ, hba⟩ := exists_rodrigues_ez_eq a
  have hconj : spinRot twoJ b.1 θ * spinDotJ twoJ ezS2.1 * (spinRot twoJ b.1 θ)ᴴ =
      spinDotJ twoJ a.1 := by
    rw [spinRot_conj_spinDotJ, hba]
  have hu : IsUnit (spinRot twoJ b.1 θ) := by
    refine ⟨⟨spinRot twoJ b.1 θ, (spinRot twoJ b.1 θ)ᴴ,
      spinRot_mul_conjTranspose twoJ b.1 θ, spinRot_conjTranspose_mul twoJ b.1 θ⟩, rfl⟩
  have hconj_exp :
      spinRot twoJ b.1 θ * spinRot twoJ ezS2.1 (2 * Real.pi) * (spinRot twoJ b.1 θ)ᴴ =
        spinRot twoJ a.1 (2 * Real.pi) := by
    have h1 := NormedSpace.exp_units_conj (𝕜 := ℂ) hu.unit
      ((-Complex.I * ((2 * Real.pi : ℝ) : ℂ)) • spinDotJ twoJ ezS2.1)
    have hinv : (↑hu.unit⁻¹ : SpinOp twoJ) = (spinRot twoJ b.1 θ)ᴴ := by
      have hmul : (spinRot twoJ b.1 θ) * (↑hu.unit⁻¹ : SpinOp twoJ) = 1 := hu.unit.mul_inv
      calc (↑hu.unit⁻¹ : SpinOp twoJ)
          = (spinRot twoJ b.1 θ)ᴴ * (spinRot twoJ b.1 θ * ↑hu.unit⁻¹) := by
            rw [← Matrix.mul_assoc, spinRot_conjTranspose_mul, Matrix.one_mul]
        _ = (spinRot twoJ b.1 θ)ᴴ := by rw [hmul, Matrix.mul_one]
    have hval : (↑hu.unit : SpinOp twoJ) = spinRot twoJ b.1 θ := rfl
    rw [hval, hinv] at h1
    change spinRot twoJ b.1 θ *
        NormedSpace.exp ((-Complex.I * ((2 * Real.pi : ℝ) : ℂ)) • spinDotJ twoJ ezS2.1) *
        (spinRot twoJ b.1 θ)ᴴ =
      NormedSpace.exp ((-Complex.I * ((2 * Real.pi : ℝ) : ℂ)) • spinDotJ twoJ a.1)
    rw [← h1]
    congr 1
    rw [mul_smul_comm, smul_mul_assoc, hconj]
  rw [← hconj_exp, spinRot_ez_two_pi, mul_smul_comm, Matrix.mul_one, smul_mul_assoc,
    spinRot_mul_conjTranspose]

/-- Eq. (3.2): `R_a(π)² = (-1)^{2j} I`. -/
lemma spinPiRot_sq (twoJ : ℕ) (a : Sphere2) :
    spinPiRot twoJ a * spinPiRot twoJ a = ((-1 : ℂ) ^ twoJ) • (1 : SpinOp twoJ) := by
  unfold spinPiRot
  rw [← spinRot_add, ← two_mul, spinRot_two_pi]

/-- Eq. (3.2): `R_a(π)† = (-1)^{2j} R_a(π)`. -/
lemma spinPiRot_conjTranspose (twoJ : ℕ) (a : Sphere2) :
    (spinPiRot twoJ a)ᴴ = ((-1 : ℂ) ^ twoJ) • spinPiRot twoJ a := by
  have hsq := spinPiRot_sq twoJ a
  have h1 : (spinPiRot twoJ a)ᴴ * (spinPiRot twoJ a * spinPiRot twoJ a) =
      (spinPiRot twoJ a)ᴴ * (((-1 : ℂ) ^ twoJ) • (1 : SpinOp twoJ)) := by rw [hsq]
  have hunit : (spinPiRot twoJ a)ᴴ * spinPiRot twoJ a = 1 :=
    spinRot_conjTranspose_mul twoJ a.1 Real.pi
  rw [← Matrix.mul_assoc, hunit, Matrix.one_mul, mul_smul_comm, Matrix.mul_one] at h1
  have h2 : ((-1 : ℂ) ^ twoJ) • spinPiRot twoJ a =
      ((-1 : ℂ) ^ twoJ) • (((-1 : ℂ) ^ twoJ) • (spinPiRot twoJ a)ᴴ) := by rw [h1]
  rw [smul_smul, ← mul_pow] at h2
  norm_num at h2
  exact h2.symm

/-- Eq. (3.2): `R_{-a}(π) = (-1)^{2j} R_a(π)`. -/
lemma spinPiRot_neg (twoJ : ℕ) (a : Sphere2) :
    spinPiRot twoJ ⟨-a.1, by simp [a.2]⟩ = ((-1 : ℂ) ^ twoJ) • spinPiRot twoJ a := by
  have h1 : spinPiRot twoJ ⟨-a.1, by simp [a.2]⟩ = (spinPiRot twoJ a)ᴴ := by
    unfold spinPiRot
    rw [spinRot_conjTranspose]
    unfold spinRot
    congr 1
    unfold spinDotJ
    ext r c
    simp only [Matrix.smul_apply, Matrix.add_apply, PiLp.neg_apply, smul_eq_mul]
    push_cast
    ring
  rw [h1, spinPiRot_conjTranspose]

end Hudson
