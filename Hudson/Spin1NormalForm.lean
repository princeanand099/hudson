/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import ChallengeDefs
import Hudson.Basic
import Hudson.RotHelpers

/-!
# Spin-1 Normal Form and Explicit Wigner Function (Lemma 6.1, Section 6.1)

Proves `lemma_6_1_spin1_normal_form`:
- (a) Every unit vector `ψ ∈ ℋ₁` is `SU(2)`-equivalent (up to global phase) to a unique
  `psiAlpha α` with `α ∈ [0, π/4]`.
- (b) For all `α ∈ [0, π/4]`, `u ∈ [-1, 1]`, and `φ ∈ ℝ`,
  `wignerPureReal canonicalSpin1Kernel (psiAlpha α) (spherePtS2 u φ) =
    spin1A (Real.sin (2 * α)) u + spin1B (Real.sin (2 * α)) u * Real.cos (2 * φ)`.
-/

open scoped Matrix ComplexConjugate BigOperators

namespace Hudson

/-! ### 1. Explicit Spin-1 Matrix Entries and Part (b) -/

private lemma sqrt2_div_two_eq : ((Real.sqrt 2 : ℝ) : ℂ) / 2 = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  push_cast; field_simp [hne]; exact hsq

private lemma spinJx2_entries :
    let s : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
    spinJx 2 = Matrix.of ![![0, s, 0], ![s, 0, s], ![0, s, 0]] := by
  intro s
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; push_cast; rfl
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp only [spinJx, spinJp, spinJm, Matrix.conjTranspose_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Fin.isValue, Fin.val_zero, Fin.val_one,
      Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, s] <;>
    norm_num <;>
    · field_simp [hne]; rw [show (2 : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 from hsq.symm]

private lemma spinJy2_entries :
    let s : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
    spinJy 2 = Matrix.of ![![0, Complex.I * s, 0], ![-Complex.I * s, 0, Complex.I * s], ![0, -Complex.I * s, 0]] := by
  intro s
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; push_cast; rfl
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp only [spinJy, spinJp, spinJm, Matrix.conjTranspose_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Fin.isValue, Fin.val_zero, Fin.val_one,
      Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, s] <;>
    norm_num <;>
    · field_simp [hne]; rw [show (2 : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 from hsq.symm]

private lemma spinJz2_entries :
    spinJz 2 = Matrix.of ![![-1, 0, 0], ![0, 0, 0], ![0, 0, 1]] := by
  ext r c; fin_cases r <;> fin_cases c <;> simp [spinJz, spinM] <;> norm_num

/-- Part (b) of Lemma 6.1: explicit Wigner function of `psiAlpha α` under `canonicalSpin1Kernel`. -/
lemma lemma_6_1_part_b (α : ℝ) (hα : α ∈ Set.Icc 0 (Real.pi / 4))
    (u : ℝ) (hu : u ∈ Set.Icc (-1 : ℝ) 1) (φ : ℝ) :
    wignerPureReal canonicalSpin1Kernel (psiAlpha α) (spherePtS2 u φ) =
      spin1A (Real.sin (2 * α)) u +
      spin1B (Real.sin (2 * α)) u * Real.cos (2 * φ) := by
  have hclamp : max (-1 : ℝ) (min 1 u) = u := by
    rw [min_eq_right hu.2, max_eq_right hu.1]
  set r : ℝ := Real.sqrt (1 - u ^ 2)
  have h1u : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
  have hr2 : r ^ 2 = 1 - u ^ 2 := Real.sq_sqrt h1u
  have hn0 : (spherePtS2 u φ).1 0 = r * Real.cos φ := by
    change Real.sqrt (1 - max (-1 : ℝ) (min 1 u) ^ 2) * Real.cos φ = _; rw [hclamp]
  have hn1 : (spherePtS2 u φ).1 1 = r * Real.sin φ := by
    change Real.sqrt (1 - max (-1 : ℝ) (min 1 u) ^ 2) * Real.sin φ = _; rw [hclamp]
  have hn2 : (spherePtS2 u φ).1 2 = u := by
    change max (-1 : ℝ) (min 1 u) = u; exact hclamp
  -- Coordinates of `psiAlpha α`: `0 ↦ sin α`, `1 ↦ 0`, `2 ↦ cos α`.
  have hψ0 : psiAlpha α 0 = (Real.sin α : ℂ) := by simp [psiAlpha, dickeBasis]
  have hψ1 : psiAlpha α 1 = 0 := by simp [psiAlpha, dickeBasis]
  have hψ2 : psiAlpha α 2 = (Real.cos α : ℂ) := by simp [psiAlpha, dickeBasis]
  -- Compute `expectVal (1)`, `expectVal (n · J)`, `expectVal ((n · J)²)`.
  have hdot_entries : ∀ a b : Fin 3,
      spinDotJ 2 (spherePtS2 u φ).1 a b =
        ((r * Real.cos φ : ℝ) : ℂ) * spinJx 2 a b +
        ((r * Real.sin φ : ℝ) : ℂ) * spinJy 2 a b +
        (u : ℂ) * spinJz 2 a b := fun a b ↦ by
    unfold spinDotJ; simp [hn0, hn1, hn2]
  have he1 : (expectVal (1 : SpinOp 2) (psiAlpha α)).re = 1 := by
    unfold expectVal
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hψ0, hψ1, hψ2, Matrix.one_apply, ↓reduceIte,
      show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
    simp only [mul_zero, zero_mul, add_zero, zero_add, mul_one, Complex.star_def,
      Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re]
    linarith [Real.sin_sq_add_cos_sq α]
  have heJ : (expectVal (spinDotJ 2 (spherePtS2 u φ).1) (psiAlpha α)).re = u * Real.cos (2 * α) := by
    unfold expectVal
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hψ0, hψ1, hψ2, mul_zero, zero_mul, add_zero, zero_add,
      star_zero, hdot_entries, spinJx2_entries, spinJy2_entries, spinJz2_entries,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    simp only [mul_zero, add_zero, zero_add, mul_one, mul_neg, Complex.star_def,
      Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_neg,
      Complex.ofReal_re]
    rw [Real.cos_two_mul']; ring
  have heJ2 : (expectVal (spinDotJ 2 (spherePtS2 u φ).1 * spinDotJ 2 (spherePtS2 u φ).1) (psiAlpha α)).re =
      u ^ 2 + (1 - u ^ 2) / 2 + ((1 - u ^ 2) / 2) * Real.sin (2 * α) * Real.cos (2 * φ) := by
    unfold expectVal
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hψ0, hψ1, hψ2, mul_zero, zero_mul, add_zero, zero_add,
      star_zero, Matrix.mul_apply, hdot_entries, spinJx2_entries, spinJy2_entries, spinJz2_entries,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    simp only [mul_zero, zero_mul, add_zero, zero_add, mul_one, mul_neg, Complex.star_def,
      Complex.conj_ofReal, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.neg_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.neg_im]
    have hinv2 : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hsc_α := Real.sin_sq_add_cos_sq α
    have hsc_φ := Real.cos_sq_add_sin_sq φ
    have hsin2α : Real.sin (2 * α) = 2 * Real.sin α * Real.cos α := Real.sin_two_mul α
    have hcos2φ : Real.cos (2 * φ) = Real.cos φ ^ 2 - Real.sin φ ^ 2 := Real.cos_two_mul' φ
    rw [hsin2α, hcos2φ]
    ring_nf
    simp only [one_div, hinv2]
    linear_combination (u ^ 2 + (1 - u ^ 2) / 2) * hsc_α +
      (r ^ 2 * (Real.sin α ^ 2 + Real.cos α ^ 2) / 2) * hsc_φ +
      ((Real.sin α ^ 2 + Real.cos α ^ 2) / 2 +
        Real.sin α * Real.cos α * (Real.cos φ ^ 2 - Real.sin φ ^ 2)) * hr2
  have hcos2α_eq : Real.sqrt (1 - Real.sin (2 * α) ^ 2) = Real.cos (2 * α) := by
    have hnn : 0 ≤ Real.cos (2 * α) := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [hα.1, Real.pi_pos], by linarith [hα.2]⟩
    rw [show 1 - Real.sin (2 * α) ^ 2 = Real.cos (2 * α) ^ 2 by linarith [Real.sin_sq_add_cos_sq (2 * α)],
      Real.sqrt_sq hnn]
  -- Assemble `wignerPureReal canonicalSpin1Kernel`.
  have hlin : wignerPureReal canonicalSpin1Kernel (psiAlpha α) (spherePtS2 u φ) =
      ((1 - Real.sqrt 10) / 3) * (expectVal (1 : SpinOp 2) (psiAlpha α)).re +
      (1 / Real.sqrt 2) * (expectVal (spinDotJ 2 (spherePtS2 u φ).1) (psiAlpha α)).re +
      (Real.sqrt 10 / 2) * (expectVal (spinDotJ 2 (spherePtS2 u φ).1 * spinDotJ 2 (spherePtS2 u φ).1) (psiAlpha α)).re := by
    unfold wignerPureReal canonicalSpin1Kernel expectVal
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_add, add_mul,
      Finset.sum_add_distrib]
    have hsmul : ∀ (a : ℝ) (M : SpinOp 2),
        (∑ r, ∑ c, star (psiAlpha α r) * ((a : ℂ) * M r c) * psiAlpha α c).re =
        a * (∑ r, ∑ c, star (psiAlpha α r) * M r c * psiAlpha α c).re := fun a M ↦ by
      have hfac : ∑ r, ∑ c, star (psiAlpha α r) * ((a : ℂ) * M r c) * psiAlpha α c =
          (a : ℂ) * ∑ r, ∑ c, star (psiAlpha α r) * M r c * psiAlpha α c := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ by ring
      rw [hfac, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [Complex.add_re, Complex.add_re, hsmul, hsmul, hsmul]
  rw [hlin, he1, heJ, heJ2]
  unfold spin1A spin1B spin1_a0 spin1_b0 spin1_c0
  rw [hcos2α_eq]
  ring

/-! ### 2. Cartesian Representation of Spin-1 and Part (a) -/

/-- Unitary Cartesian-to-Dicke map `ℂ³ → ℋ₁`:
`z = (z_x, z_y, z_z) ↦ ((z_x + i z_y)/√2, z_z, (-z_x + i z_y)/√2)`. -/
noncomputable def cartToDicke (z : Fin 3 → ℂ) : SpinHilbert 2 :=
  let s : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  WithLp.toLp 2 ![s * (z 0 + Complex.I * z 1), z 2, s * (-z 0 + Complex.I * z 1)]

/-- Inverse Dicke-to-Cartesian map `ℋ₁ → ℂ³`. -/
noncomputable def dickeToCart (ψ : SpinHilbert 2) : Fin 3 → ℂ :=
  let s : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  ![s * (ψ 0 - ψ 2), -Complex.I * s * (ψ 0 + ψ 2), ψ 1]

lemma cartToDicke_dickeToCart (ψ : SpinHilbert 2) : cartToDicke (dickeToCart ψ) = ψ := by
  have hsq2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = 1 / 2 := by
    rw [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by norm_num)]; push_cast; norm_num
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  ext i; fin_cases i <;>
    · simp only [cartToDicke, dickeToCart, WithLp.ofLp_toLp, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_div]
      try (ring_nf; simp only [hI2, hsq2]; ring)

lemma dickeToCart_norm_sq (ψ : SpinHilbert 2) :
    ‖dickeToCart ψ 0‖ ^ 2 + ‖dickeToCart ψ 1‖ ^ 2 + ‖dickeToCart ψ 2‖ ^ 2 = ‖ψ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [dickeToCart, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Complex.sq_norm, Complex.normSq_apply]
  have hsq2 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  nlinarith [hsq2]

/-- Infinitesimal action: `spinDotJ 2 a *ᵥ cartToDicke z = cartToDicke (i (a × z))`. -/
lemma spinDotJ2_cartToDicke (a : Vec3) (z : Fin 3 → ℂ) :
    spinDotJ 2 a *ᵥ (cartToDicke z).ofLp =
      (cartToDicke ![Complex.I * ((a 1 : ℂ) * z 2 - (a 2 : ℂ) * z 1),
                     Complex.I * ((a 2 : ℂ) * z 0 - (a 0 : ℂ) * z 2),
                     Complex.I * ((a 0 : ℂ) * z 1 - (a 1 : ℂ) * z 0)]).ofLp := by
  have hsq2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = 1 / 2 := by
    rw [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by norm_num)]; push_cast; norm_num
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  ext r; fin_cases r <;>
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue,
        Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        spinDotJ, spinJx2_entries, spinJy2_entries, spinJz2_entries, cartToDicke, WithLp.ofLp_toLp,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, one_div]
      ring_nf; try (simp only [hI2, hsq2]; ring)

/-- `SO(3)` action on `ℂ³` via `rodriguesVec` on real and imaginary parts. -/
noncomputable def rodriguesC (a : Sphere2) (θ : ℝ) (z : Fin 3 → ℂ) : Fin 3 → ℂ :=
  fun i ↦
    ((rodriguesVec a θ (WithLp.toLp 2 (fun k ↦ (z k).re)) i : ℝ) : ℂ) +
    Complex.I * ((rodriguesVec a θ (WithLp.toLp 2 (fun k ↦ (z k).im)) i : ℝ) : ℂ)

lemma spinRot2_cartToDicke (a : Sphere2) (θ : ℝ) (z : Fin 3 → ℂ) :
    spinRot 2 a.1 θ *ᵥ (cartToDicke z).ofLp = (cartToDicke (rodriguesC a θ z)).ofLp := by
  let g : ℝ → Fin 3 → ℂ := fun s ↦ spinRot 2 a.1 (-s) *ᵥ (cartToDicke (rodriguesC a s z)).ofLp
  have hg_deriv : ∀ (s : ℝ) (r : Fin 3), HasDerivAt (fun t ↦ g t r) 0 s := by
    intro s r
    have hA : ∀ (t : ℝ) (c : Fin 3), HasDerivAt (fun u ↦ spinRot 2 a.1 (-u) r c)
        ((spinRot 2 a.1 (-t) * (Complex.I • spinDotJ 2 a.1)) r c) t := fun t c ↦
      hasDerivAt_spinRot_neg_entry 2 a.1 t r c
    have hrodC_deriv : ∀ (i : Fin 3), HasDerivAt (fun u ↦ rodriguesC a u z i)
        ((![(a.1 1 : ℂ) * rodriguesC a s z 2 - (a.1 2 : ℂ) * rodriguesC a s z 1,
            (a.1 2 : ℂ) * rodriguesC a s z 0 - (a.1 0 : ℂ) * rodriguesC a s z 2,
            (a.1 0 : ℂ) * rodriguesC a s z 1 - (a.1 1 : ℂ) * rodriguesC a s z 0] : Fin 3 → ℂ) i) s := by
      intro i
      have hvec : ∀ (v : Vec3), HasDerivAt (fun u ↦ rodriguesVec a u v i)
          (cross3 a.1 (rodriguesVec a s v) i) s := by
        intro v
        have ha : a.1 0 ^ 2 + a.1 1 ^ 2 + a.1 2 ^ 2 = 1 := by
          have := norm_sq_vec3 a.1; rw [a.2, one_pow] at this; exact this.symm
        have hd : HasDerivAt (fun u : ℝ ↦
            Real.cos u * v i + Real.sin u * cross3 a.1 v i + (1 - Real.cos u) * dot3 a.1 v * a.1 i)
            ((-Real.sin s) * v i + Real.cos s * cross3 a.1 v i + Real.sin s * dot3 a.1 v * a.1 i) s := by
          have h1 := (Real.hasDerivAt_cos s).mul_const (v i)
          have h2 := (Real.hasDerivAt_sin s).mul_const (cross3 a.1 v i)
          have h3 := (((hasDerivAt_const s (1 : ℝ)).sub (Real.hasDerivAt_cos s)).mul_const (dot3 a.1 v)).mul_const (a.1 i)
          convert (h1.add h2).add h3 using 1; ring
        convert hd using 1
        · funext u; simp [rodriguesVec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        · have ha0 : a.1 0 ^ 2 = 1 - a.1 1 ^ 2 - a.1 2 ^ 2 := by linarith
          fin_cases i <;>
          · simp only [rodriguesVec, cross3, dot3, mkVec3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
              Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val]
            ring_nf; rw [ha0]; ring
      have hd_re := (hvec (WithLp.toLp 2 (fun k ↦ (z k).re))).ofReal_comp
      have hd_im := (hvec (WithLp.toLp 2 (fun k ↦ (z k).im))).ofReal_comp.const_mul Complex.I
      have hsum := hd_re.add hd_im
      convert hsum using 1
      · funext u; rfl
      · fin_cases i <;> simp [rodriguesC, cross3, mkVec3] <;> ring
    have hcart_deriv : ∀ c : Fin 3,
        HasDerivAt (fun u ↦ (cartToDicke (rodriguesC a u z)).ofLp c)
          ((-Complex.I • (spinDotJ 2 a.1 *ᵥ (cartToDicke (rodriguesC a s z)).ofLp)) c) s := by
      intro c
      rw [spinDotJ2_cartToDicke]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      fin_cases c
      · have h := ((hrodC_deriv 0).add ((hrodC_deriv 1).const_mul Complex.I)).const_mul ((1 / Real.sqrt 2 : ℝ) : ℂ)
        refine h.congr_deriv ?_
        change ((1 / Real.sqrt 2 : ℝ) : ℂ) *
            (((a.1 1 : ℂ) * rodriguesC a s z 2 - (a.1 2 : ℂ) * rodriguesC a s z 1) +
              Complex.I * ((a.1 2 : ℂ) * rodriguesC a s z 0 - (a.1 0 : ℂ) * rodriguesC a s z 2)) =
          -Complex.I * (((1 / Real.sqrt 2 : ℝ) : ℂ) *
            (Complex.I * ((a.1 1 : ℂ) * rodriguesC a s z 2 - (a.1 2 : ℂ) * rodriguesC a s z 1) +
              Complex.I * (Complex.I * ((a.1 2 : ℂ) * rodriguesC a s z 0 - (a.1 0 : ℂ) * rodriguesC a s z 2))))
        linear_combination (((1 / Real.sqrt 2 : ℝ) : ℂ) *
          (((a.1 1 : ℂ) * rodriguesC a s z 2 - (a.1 2 : ℂ) * rodriguesC a s z 1) +
            Complex.I * ((a.1 2 : ℂ) * rodriguesC a s z 0 - (a.1 0 : ℂ) * rodriguesC a s z 2))) * hI2
      · refine (hrodC_deriv 2).congr_deriv ?_
        change (a.1 0 : ℂ) * rodriguesC a s z 1 - (a.1 1 : ℂ) * rodriguesC a s z 0 =
          -Complex.I * (Complex.I * ((a.1 0 : ℂ) * rodriguesC a s z 1 - (a.1 1 : ℂ) * rodriguesC a s z 0))
        linear_combination ((a.1 0 : ℂ) * rodriguesC a s z 1 - (a.1 1 : ℂ) * rodriguesC a s z 0) * hI2
      · have h := (((hrodC_deriv 0).neg).add ((hrodC_deriv 1).const_mul Complex.I)).const_mul ((1 / Real.sqrt 2 : ℝ) : ℂ)
        refine h.congr_deriv ?_
        change ((1 / Real.sqrt 2 : ℝ) : ℂ) *
            (-((a.1 1 : ℂ) * rodriguesC a s z 2 - (a.1 2 : ℂ) * rodriguesC a s z 1) +
              Complex.I * ((a.1 2 : ℂ) * rodriguesC a s z 0 - (a.1 0 : ℂ) * rodriguesC a s z 2)) =
          -Complex.I * (((1 / Real.sqrt 2 : ℝ) : ℂ) *
            (-(Complex.I * ((a.1 1 : ℂ) * rodriguesC a s z 2 - (a.1 2 : ℂ) * rodriguesC a s z 1)) +
              Complex.I * (Complex.I * ((a.1 2 : ℂ) * rodriguesC a s z 0 - (a.1 0 : ℂ) * rodriguesC a s z 2))))
        linear_combination (((1 / Real.sqrt 2 : ℝ) : ℂ) *
          (-((a.1 1 : ℂ) * rodriguesC a s z 2 - (a.1 2 : ℂ) * rodriguesC a s z 1) +
            Complex.I * ((a.1 2 : ℂ) * rodriguesC a s z 0 - (a.1 0 : ℂ) * rodriguesC a s z 2))) * hI2
    have hgr : (fun t ↦ g t r) = fun t ↦ ∑ c : Fin 3, spinRot 2 a.1 (-t) r c * (cartToDicke (rodriguesC a t z)).ofLp c := by
      funext t; simp [g, Matrix.mulVec, dotProduct]
    rw [hgr]
    have hsum := HasDerivAt.sum (u := Finset.univ) (A := fun c t ↦ spinRot 2 a.1 (-t) r c * (cartToDicke (rodriguesC a t z)).ofLp c)
      fun c _ ↦ (hA s c).mul (hcart_deriv c)
    have hsum' : HasDerivAt (fun t ↦ ∑ c : Fin 3, spinRot 2 a.1 (-t) r c * (cartToDicke (rodriguesC a t z)).ofLp c)
        (∑ c : Fin 3, ((spinRot 2 a.1 (-s) * (Complex.I • spinDotJ 2 a.1)) r c * (cartToDicke (rodriguesC a s z)).ofLp c +
          spinRot 2 a.1 (-s) r c * (-Complex.I • (spinDotJ 2 a.1 *ᵥ (cartToDicke (rodriguesC a s z)).ofLp)) c)) s := by
      convert hsum using 1
      funext t; simp [Finset.sum_apply]
    convert hsum' using 1
    rw [Finset.sum_add_distrib]
    have h1 : ∑ c : Fin 3, (spinRot 2 a.1 (-s) * (Complex.I • spinDotJ 2 a.1)) r c *
        (cartToDicke (rodriguesC a s z)).ofLp c =
        Complex.I * ((spinRot 2 a.1 (-s) * spinDotJ 2 a.1) *ᵥ (cartToDicke (rodriguesC a s z)).ofLp) r := by
      simp only [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ by ring
    have h2 : ∑ c : Fin 3, spinRot 2 a.1 (-s) r c *
        (-Complex.I • (spinDotJ 2 a.1 *ᵥ (cartToDicke (rodriguesC a s z)).ofLp)) c =
        -Complex.I * ((spinRot 2 a.1 (-s) * spinDotJ 2 a.1) *ᵥ (cartToDicke (rodriguesC a s z)).ofLp) r := by
      have hassoc := congr_fun (Matrix.mulVec_mulVec (cartToDicke (rodriguesC a s z)).ofLp (spinRot 2 a.1 (-s)) (spinDotJ 2 a.1)) r
      rw [← hassoc]
      change ∑ c : Fin 3, spinRot 2 a.1 (-s) r c *
          (-Complex.I * (spinDotJ 2 a.1 *ᵥ (cartToDicke (rodriguesC a s z)).ofLp) c) =
        -Complex.I * ∑ c : Fin 3, spinRot 2 a.1 (-s) r c *
          (spinDotJ 2 a.1 *ᵥ (cartToDicke (rodriguesC a s z)).ofLp) c
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ by ring
    rw [h1, h2]; ring
  have hg_const : g θ = g 0 := by
    ext r; exact is_const_of_deriv_eq_zero (fun s ↦ (hg_deriv s r).differentiableAt)
      (fun s ↦ (hg_deriv s r).deriv) θ 0
  have hrod0 : rodriguesC a 0 z = z := by
    funext i; unfold rodriguesC; rw [rodriguesVec_zero, rodriguesVec_zero]
    simpa [mul_comm] using Complex.re_add_im (z i)
  have hg0 : g 0 = (cartToDicke z).ofLp := by
    dsimp [g]; rw [neg_zero, spinRot_zero, Matrix.one_mulVec, hrod0]
  have hmul := congr_arg (spinRot 2 a.1 θ *ᵥ ·) (hg_const.trans hg0)
  dsimp [g] at hmul
  rw [Matrix.mulVec_mulVec, ← spinRot_add, add_neg_cancel, spinRot_zero, Matrix.one_mulVec] at hmul
  exact hmul.symm

/-- Any right-handed ONB `(e1, e2, e3)` is mapped to `(ey, -ex, ez)` by a product of two
Rodrigues rotations. -/
lemma exists_two_rodrigues_onb_to_ey_negex_ez (e1 e2 e3 : Vec3)
    (honb : IsRightHandedONB e1 e2 e3) :
    ∃ (a1 a2 : Sphere2) (θ1 θ2 : ℝ),
      rodriguesVec a2 θ2 (rodriguesVec a1 θ1 e1) = eyS2.1 ∧
      rodriguesVec a2 θ2 (rodriguesVec a1 θ1 e2) = -exS2.1 ∧
      rodriguesVec a2 θ2 (rodriguesVec a1 θ1 e3) = ezS2.1 := by
  -- Step 1: Rotate `e3` to `ezS2` via `a1, (-θ1)` from `exists_rodrigues_ez_eq ⟨e3, honb.2.2.1⟩`.
  obtain ⟨a1, θ0, h1⟩ := exists_rodrigues_ez_eq ⟨e3, honb.2.2.1⟩
  let θ1 := -θ0
  have he3' : rodriguesVec a1 θ1 e3 = ezS2.1 := by
    have h1v : rodriguesVec a1 θ0 ezS2.1 = e3 := h1
    rw [← h1v, rodriguesVec_add, neg_add_cancel, rodriguesVec_zero]
  let f1 : Vec3 := rodriguesVec a1 θ1 e1
  let f2 : Vec3 := rodriguesVec a1 θ1 e2
  have hf1_norm : ‖f1‖ = 1 := norm_rodriguesVec a1 θ1 ⟨e1, honb.1⟩
  have hf1_orth : dot3 f1 ezS2.1 = 0 := by
    rw [← he3']; dsimp [f1]; rw [rodriguesVec_dot3]; exact honb.2.2.2.2.1
  have hf1_z : f1 2 = 0 := by
    simp only [dot3, ezS2, mkVec3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hf1_orth; linarith
  have hf1_xy : f1 0 ^ 2 + f1 1 ^ 2 = 1 := by
    have := norm_sq_vec3 f1; rw [hf1_norm, one_pow, hf1_z] at this; linarith
  -- Step 2: Rotate around `ezS2` by `θ2` to map `f1 = (cos φ, sin φ, 0)` to `eyS2 = (0, 1, 0)`.
  let z0 : ℂ := ⟨f1 0, f1 1⟩
  have hz0_norm : ‖z0‖ = 1 := by
    have hsq : ‖z0‖ ^ 2 = 1 := by rw [Complex.sq_norm, Complex.normSq_apply]; dsimp [z0]; linarith [hf1_xy]
    nlinarith [norm_nonneg z0]
  have hz0_ne : z0 ≠ 0 := fun h ↦ by rw [h, norm_zero] at hz0_norm; norm_num at hz0_norm
  let θ2 := Real.pi / 2 - Complex.arg z0
  have hcos_arg : Real.cos (Complex.arg z0) = f1 0 := by
    simpa [hz0_norm, z0] using Complex.cos_arg hz0_ne
  have hsin_arg : Real.sin (Complex.arg z0) = f1 1 := by
    simpa [hz0_norm, z0] using Complex.sin_arg z0
  have hcos2 : Real.cos θ2 = f1 1 := by
    dsimp [θ2]; rw [Real.cos_pi_div_two_sub, hsin_arg]
  have hsin2 : Real.sin θ2 = f1 0 := by
    dsimp [θ2]; rw [Real.sin_pi_div_two_sub, hcos_arg]
  refine ⟨a1, ezS2, θ1, θ2, ?_, ?_, ?_⟩
  · change rodriguesVec ezS2 θ2 f1 = eyS2.1
    ext i; fin_cases i <;>
      simp [rodriguesVec, cross3, dot3, ezS2, eyS2, mkVec3, hcos2, hsin2, hf1_z] <;>
      nlinarith [hf1_xy]
  · -- Since `R2 R1` preserves `cross3`, `R2 f2 = ez × R2 f1 = ez × ey = -ex`!
    have hf2_eq : f2 = cross3 ezS2.1 f1 := by
      have hf2_norm : ‖f2‖ = 1 := norm_rodriguesVec a1 θ1 ⟨e2, honb.2.1⟩
      have hf12 : dot3 f1 f2 = 0 := by dsimp [f1, f2]; rw [rodriguesVec_dot3]; exact honb.2.2.2.1
      have hf2z : dot3 f2 ezS2.1 = 0 := by rw [← he3']; dsimp [f2]; rw [rodriguesVec_dot3]; exact honb.2.2.2.2.2.1
      have hdet : dot3 (cross3 f1 f2) ezS2.1 = 1 := by
        -- `cross3 (rodriguesVec a1 θ1 e1) (rodriguesVec a1 θ1 e2) = rodriguesVec a1 θ1 (cross3 e1 e2)`
        have hcr : cross3 f1 f2 = rodriguesVec a1 θ1 (cross3 e1 e2) := by
          dsimp [f1, f2]; exact rodriguesVec_cross3 a1 θ1 e1 e2
        rw [hcr, honb.2.2.2.2.2.2, he3']; unfold dot3 ezS2 mkVec3; norm_num
      have hf2_z : f2 2 = 0 := by
        simp only [dot3, ezS2, mkVec3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hf2z; linarith
      simp only [dot3, cross3, ezS2, mkVec3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hf12 hdet
      rw [hf1_z, hf2_z] at hf12 hdet
      ext i; fin_cases i
      · simp only [cross3, ezS2, mkVec3, Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, hf1_z]
        linear_combination f1 0 * hf12 - f1 1 * hdet - f2 0 * hf1_xy
      · simp only [cross3, ezS2, mkVec3, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, hf1_z]
        linear_combination f1 1 * hf12 + f1 0 * hdet - f2 1 * hf1_xy
      · simp only [cross3, ezS2, mkVec3, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, hf2_z]
        ring
    have hR2_f1 : rodriguesVec ezS2 θ2 f1 = eyS2.1 := by
      ext i; fin_cases i <;>
        simp [rodriguesVec, cross3, dot3, ezS2, eyS2, mkVec3, hcos2, hsin2, hf1_z] <;>
        nlinarith [hf1_xy]
    change rodriguesVec ezS2 θ2 f2 = -exS2.1
    rw [hf2_eq, ← rodriguesVec_cross3, hR2_f1]
    have hR2_ez : rodriguesVec ezS2 θ2 ezS2.1 = ezS2.1 := by
      ext i; fin_cases i <;> simp [rodriguesVec, cross3, dot3, ezS2, mkVec3]
    rw [hR2_ez]
    ext i; fin_cases i <;> simp [cross3, ezS2, eyS2, exS2, mkVec3]
  · rw [he3']
    ext i; fin_cases i <;> simp [rodriguesVec, cross3, dot3, ezS2, mkVec3]

/-- Bloch vector squared norm is invariant under `IsSU2EquivSpin1`. -/
lemma bloch_norm_sq_eq_of_isSU2EquivSpin1 {ψ φ : SpinHilbert 2} (h : IsSU2EquivSpin1 ψ φ) :
    (expectVal (spinJx 2) ψ).re ^ 2 + (expectVal (spinJy 2) ψ).re ^ 2 + (expectVal (spinJz 2) ψ).re ^ 2 =
    (expectVal (spinJx 2) φ).re ^ 2 + (expectVal (spinJy 2) φ).re ^ 2 + (expectVal (spinJz 2) φ).re ^ 2 := by
  -- For any `U = spinRot 2 a θ`, `v(U ψ) = rodriguesVec a θ v(ψ)` (an isometry).
  have hstep : ∀ (a : Sphere2) (θ : ℝ) (χ : SpinHilbert 2),
      let χ' : SpinHilbert 2 := WithLp.toLp 2 (fun r ↦ ∑ c, spinRot 2 a.1 θ r c * χ c)
      (expectVal (spinJx 2) χ').re ^ 2 + (expectVal (spinJy 2) χ').re ^ 2 + (expectVal (spinJz 2) χ').re ^ 2 =
      (expectVal (spinJx 2) χ).re ^ 2 + (expectVal (spinJy 2) χ).re ^ 2 + (expectVal (spinJz 2) χ).re ^ 2 := by
    intro a θ χ χ'
    let v : Vec3 := mkVec3 (expectVal (spinJx 2) χ).re (expectVal (spinJy 2) χ).re (expectVal (spinJz 2) χ).re
    let v' : Vec3 := mkVec3 (expectVal (spinJx 2) χ').re (expectVal (spinJy 2) χ').re (expectVal (spinJz 2) χ').re
    have hdot_eq : ∀ n : Sphere2, dot3 n.1 v' = dot3 (rodriguesVec a (-θ) n.1) v := by
      intro n
      have h1 : dot3 n.1 v' = (expectVal (spinDotJ 2 n.1) χ').re := by
        unfold dot3 v' mkVec3 spinDotJ expectVal
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_add, add_mul,
          Finset.sum_add_distrib, Complex.add_re, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        have hs : ∀ (t : ℝ) (M : SpinOp 2),
            (∑ r, ∑ c, star (χ' r) * ((t : ℂ) * M r c) * χ' c).re =
            t * (∑ r, ∑ c, star (χ' r) * M r c * χ' c).re := fun t M ↦ by
          have hf : ∑ r, ∑ c, star (χ' r) * ((t : ℂ) * M r c) * χ' c =
              (t : ℂ) * ∑ r, ∑ c, star (χ' r) * M r c * χ' c := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ by ring
          rw [hf, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        rw [hs, hs, hs]
      have h2 : dot3 (rodriguesVec a (-θ) n.1) v = (expectVal (spinDotJ 2 (rodriguesVec a (-θ) n.1)) χ).re := by
        unfold dot3 v mkVec3 spinDotJ expectVal
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_add, add_mul,
          Finset.sum_add_distrib, Complex.add_re, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        have hs : ∀ (t : ℝ) (M : SpinOp 2),
            (∑ r, ∑ c, star (χ r) * ((t : ℂ) * M r c) * χ c).re =
            t * (∑ r, ∑ c, star (χ r) * M r c * χ c).re := fun t M ↦ by
          have hf : ∑ r, ∑ c, star (χ r) * ((t : ℂ) * M r c) * χ c =
              (t : ℂ) * ∑ r, ∑ c, star (χ r) * M r c * χ c := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ by ring
          rw [hf, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        rw [hs, hs, hs]
      rw [h1, h2]
      congr 1
      have hcov : (spinRot 2 a.1 θ)ᴴ * spinDotJ 2 n.1 * spinRot 2 a.1 θ =
          spinDotJ 2 (rodriguesVec a (-θ) n.1) := by
        have h := spinRot_conj_spinDotJ 2 a (-θ) n.1
        rw [spinRot_neg_eq_conjTranspose, Matrix.conjTranspose_conjTranspose] at h
        exact h
      rw [← hcov]
      unfold expectVal χ'
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum,
        star_sum, star_mul', star_star]
      rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext c
        rw [Finset.sum_comm]
        arg 2; ext k
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦
        Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    have hv'_eq : v' = rodriguesVec a θ v := by
      ext i
      have hcoord : ∀ e : Sphere2, dot3 e.1 v' = dot3 e.1 (rodriguesVec a θ v) := fun e ↦ by
        rw [hdot_eq e, ← rodriguesVec_dot3 a θ (rodriguesVec a (-θ) e.1) v,
          rodriguesVec_add, add_neg_cancel, rodriguesVec_zero]
      fin_cases i
      · simpa [dot3, exS2, mkVec3] using hcoord exS2
      · simpa [dot3, eyS2, mkVec3] using hcoord eyS2
      · simpa [dot3, ezS2, mkVec3] using hcoord ezS2
    have hnorm := congr_arg (fun w : Vec3 ↦ ‖w‖ ^ 2) hv'_eq
    have hrod_norm : ‖rodriguesVec a θ v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [norm_sq_vec3, norm_sq_vec3]
      have hdot := rodriguesVec_dot3 a θ v v
      have hv_self : ∀ u : Vec3, dot3 u u = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := fun u ↦ by unfold dot3; ring
      rw [← hv_self, ← hv_self]; exact hdot
    rw [hrod_norm, norm_sq_vec3, norm_sq_vec3] at hnorm
    simpa [v, v', mkVec3] using hnorm
  obtain ⟨U, γ, ⟨a1, a2, a3, θ1, θ2, θ3, rfl⟩, hφ⟩ := h
  let χ1 : SpinHilbert 2 := WithLp.toLp 2 (fun r ↦ ∑ c, spinRot 2 a3.1 θ3 r c * ψ c)
  let χ2 : SpinHilbert 2 := WithLp.toLp 2 (fun r ↦ ∑ c, spinRot 2 a2.1 θ2 r c * χ1 c)
  let χ3 : SpinHilbert 2 := WithLp.toLp 2 (fun r ↦ ∑ c, spinRot 2 a1.1 θ1 r c * χ2 c)
  have hχ3_eq : ∀ r : Fin 3, Complex.exp (Complex.I * (γ : ℂ)) * χ3 r = φ r := by
    intro r
    rw [← hφ r]
    congr 1
    dsimp [χ3, χ2, χ1]
    simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    ring
  have hphase : ∀ M : SpinOp 2, expectVal M φ = expectVal M χ3 := by
    intro M; unfold expectVal
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← hχ3_eq r, ← hχ3_eq c, star_mul']
    have hunit : star (Complex.exp (Complex.I * (γ : ℂ))) * Complex.exp (Complex.I * (γ : ℂ)) = 1 := by
      rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
        ← Complex.exp_add]
      have : -Complex.I * (γ : ℂ) + Complex.I * (γ : ℂ) = 0 := by ring
      rw [this, Complex.exp_zero]
    rw [mul_comm (star (Complex.exp (Complex.I * (γ : ℂ)))) (star (χ3 r))]
    calc star (χ3 r) * star (Complex.exp (Complex.I * (γ : ℂ))) * M r c *
            (Complex.exp (Complex.I * (γ : ℂ)) * χ3 c)
        = (star (Complex.exp (Complex.I * (γ : ℂ))) * Complex.exp (Complex.I * (γ : ℂ))) *
            (star (χ3 r) * M r c * χ3 c) := by ring
      _ = star (χ3 r) * M r c * χ3 c := by rw [hunit, one_mul]
  rw [hphase, hphase, hphase, hstep a1 θ1 χ2, hstep a2 θ2 χ1, hstep a3 θ3 ψ]

private lemma bloch_psiAlpha (t : ℝ) :
    (expectVal (spinJx 2) (psiAlpha t)).re ^ 2 +
    (expectVal (spinJy 2) (psiAlpha t)).re ^ 2 +
    (expectVal (spinJz 2) (psiAlpha t)).re ^ 2 = Real.cos (2 * t) ^ 2 := by
  have h0 : psiAlpha t 0 = (Real.sin t : ℂ) := by simp [psiAlpha, dickeBasis]
  have h1 : psiAlpha t 1 = 0 := by simp [psiAlpha, dickeBasis]
  have h2 : psiAlpha t 2 = (Real.cos t : ℂ) := by simp [psiAlpha, dickeBasis]
  have hx : (expectVal (spinJx 2) (psiAlpha t)).re = 0 := by
    unfold expectVal
    simp [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, h0, h1, h2, spinJx2_entries]
  have hy : (expectVal (spinJy 2) (psiAlpha t)).re = 0 := by
    unfold expectVal
    simp [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, h0, h1, h2, spinJy2_entries]
  have hz : (expectVal (spinJz 2) (psiAlpha t)).re = Real.cos (2 * t) := by
    unfold expectVal
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, h0, h1, h2, spinJz2_entries, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, zero_mul,
      add_zero, zero_add, mul_one, mul_neg, Complex.star_def, Complex.conj_ofReal,
      ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_neg, Complex.ofReal_re]
    rw [Real.cos_two_mul']; ring
  rw [hx, hy, hz]; ring

set_option maxHeartbeats 800000 in
/-- **Lemma 6.1 (Spin-1 Normal Form and Wigner Function)** (Section 6.1, Eqs. 6.1–6.4, p. 19). -/
theorem lemma_6_1_spin1_normal_form :
    (∀ ψ : SpinHilbert 2, ‖ψ‖ = 1 →
      ∃! α : ℝ, α ∈ Set.Icc 0 (Real.pi / 4) ∧ IsSU2EquivSpin1 ψ (psiAlpha α)) ∧
    (∀ (α : ℝ), α ∈ Set.Icc 0 (Real.pi / 4) →
      ∀ (u : ℝ), u ∈ Set.Icc (-1 : ℝ) 1 → ∀ (φ : ℝ),
        wignerPureReal canonicalSpin1Kernel (psiAlpha α) (spherePtS2 u φ) =
          spin1A (Real.sin (2 * α)) u +
          spin1B (Real.sin (2 * α)) u * Real.cos (2 * φ)) := by
  refine ⟨?_, fun α hα u hu φ ↦ lemma_6_1_part_b α hα u hu φ⟩
  intro ψ hψ
  -- Step 1: Existence via Cartesian vector `z = dickeToCart ψ`.
  let z0 : Fin 3 → ℂ := dickeToCart ψ
  let zz : ℂ := z0 0 ^ 2 + z0 1 ^ 2 + z0 2 ^ 2
  let γ0 : ℝ := -(Complex.arg zz) / 2
  let z : Fin 3 → ℂ := fun i ↦ Complex.exp (Complex.I * (γ0 : ℂ)) * z0 i
  let v : Vec3 := WithLp.toLp 2 (fun i ↦ (z i).re)
  let w : Vec3 := WithLp.toLp 2 (fun i ↦ (z i).im)
  have hnorm_vw : ‖v‖ ^ 2 + ‖w‖ ^ 2 = 1 := by
    have hz_norm : ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 + ‖z 2‖ ^ 2 = 1 := by
      have hexp1 : ‖Complex.exp (Complex.I * (γ0 : ℂ))‖ = 1 := by
        rw [show Complex.I * (γ0 : ℂ) = (γ0 : ℂ) * Complex.I by ring, Complex.norm_exp_ofReal_mul_I]
      simp only [z, norm_mul, hexp1, one_mul]
      rw [dickeToCart_norm_sq, hψ, one_pow]
    rw [norm_sq_vec3, norm_sq_vec3]
    simp only [v, w, Complex.sq_norm, Complex.normSq_apply] at hz_norm ⊢
    linarith
  have hzz_phase : (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2).im = 0 ∧ 0 ≤ (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2).re := by
    have hfac : z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 = Complex.exp (Complex.I * (2 * γ0 : ℂ)) * zz := by
      dsimp [z, zz]
      have h2 : Complex.exp (Complex.I * (γ0 : ℂ)) ^ 2 = Complex.exp (Complex.I * (2 * γ0 : ℂ)) := by
        rw [sq, ← Complex.exp_add]; congr 1; ring
      linear_combination (z0 0 ^ 2 + z0 1 ^ 2 + z0 2 ^ 2) * h2
    rw [hfac]
    by_cases hzz0 : zz = 0
    · rw [hzz0, mul_zero]; simp
    · have hpolar := Complex.norm_mul_exp_arg_mul_I zz
      have h2γ : Complex.I * (2 * γ0 : ℂ) + (Complex.arg zz : ℂ) * Complex.I = 0 := by
        dsimp [γ0]; push_cast; ring
      have heq : Complex.exp (Complex.I * (2 * γ0 : ℂ)) * zz = (‖zz‖ : ℂ) := by
        calc Complex.exp (Complex.I * (2 * γ0 : ℂ)) * zz
            = Complex.exp (Complex.I * (2 * γ0 : ℂ)) * ((‖zz‖ : ℂ) * Complex.exp ((Complex.arg zz : ℂ) * Complex.I)) := by
              rw [hpolar]
          _ = (‖zz‖ : ℂ) * (Complex.exp (Complex.I * (2 * γ0 : ℂ)) * Complex.exp ((Complex.arg zz : ℂ) * Complex.I)) := by ring
          _ = (‖zz‖ : ℂ) * Complex.exp (Complex.I * (2 * γ0 : ℂ) + (Complex.arg zz : ℂ) * Complex.I) := by
              rw [Complex.exp_add]
          _ = (‖zz‖ : ℂ) := by rw [h2γ, Complex.exp_zero, mul_one]
      rw [heq]; exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact norm_nonneg _⟩
  have hvw_orth : dot3 v w = 0 := by
    have him := hzz_phase.1
    simp only [sq, Complex.add_im, Complex.mul_im] at him
    unfold dot3 v w; linarith
  have hv_ge_w : ‖w‖ ≤ ‖v‖ := by
    have hre := hzz_phase.2
    simp only [sq, Complex.add_re, Complex.mul_re] at hre
    have hdiff : ‖v‖ ^ 2 - ‖w‖ ^ 2 = (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2).re := by
      rw [norm_sq_vec3, norm_sq_vec3]; simp only [v, w, sq, Complex.add_re, Complex.mul_re]; ring
    nlinarith [norm_nonneg v, norm_nonneg w]
  have hv_pos : 0 < ‖v‖ := by nlinarith [norm_nonneg v, norm_nonneg w]
  -- Build a right-handed ONB `(e1, e2, e3)` with `v = ‖v‖ • e1` and `w = ‖w‖ • e2`.
  let e1 : Vec3 := ‖v‖⁻¹ • v
  have he1_norm : ‖e1‖ = 1 := by
    dsimp [e1]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hv_pos, inv_mul_cancel₀ hv_pos.ne']
  have hex_e2 : ∃ e2 : Vec3, ‖e2‖ = 1 ∧ dot3 e1 e2 = 0 ∧ w = ‖w‖ • e2 := by
    by_cases hw0 : ‖w‖ = 0
    · obtain ⟨b, θ, hb⟩ := exists_rodrigues_ez_eq ⟨e1, he1_norm⟩
      let e2 : Vec3 := rodriguesVec b θ exS2.1
      refine ⟨e2, norm_rodriguesVec b θ exS2, ?_, ?_⟩
      · have he1_eq : rodriguesVec b θ ezS2.1 = e1 := hb
        rw [← he1_eq]; dsimp [e2]; rw [rodriguesVec_dot3]; unfold dot3 ezS2 exS2 mkVec3; norm_num
      · rw [hw0, zero_smul]; exact norm_eq_zero.mp hw0
    · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
      refine ⟨‖w‖⁻¹ • w, ?_, ?_, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hw_pos, inv_mul_cancel₀ hw_pos.ne']
      · unfold dot3 e1 at *; simp only [PiLp.smul_apply, smul_eq_mul]
        calc ‖v‖⁻¹ * v 0 * (‖w‖⁻¹ * w 0) + ‖v‖⁻¹ * v 1 * (‖w‖⁻¹ * w 1) + ‖v‖⁻¹ * v 2 * (‖w‖⁻¹ * w 2)
            = ‖v‖⁻¹ * ‖w‖⁻¹ * (v 0 * w 0 + v 1 * w 1 + v 2 * w 2) := by ring
          _ = 0 := by rw [hvw_orth, mul_zero]
      · rw [smul_smul, mul_inv_cancel₀ hw_pos.ne', one_smul]
  obtain ⟨e2, he2_norm, he12, hw_eq⟩ := hex_e2
  let e3 : Vec3 := cross3 e1 e2
  have honb : IsRightHandedONB e1 e2 e3 := by
    have he1_sq : e1 0 ^ 2 + e1 1 ^ 2 + e1 2 ^ 2 = 1 := by
      have := norm_sq_vec3 e1; rw [he1_norm, one_pow] at this; exact this.symm
    have he2_sq : e2 0 ^ 2 + e2 1 ^ 2 + e2 2 ^ 2 = 1 := by
      have := norm_sq_vec3 e2; rw [he2_norm, one_pow] at this; exact this.symm
    have he3_norm : ‖e3‖ = 1 := by
      have hsq : ‖e3‖ ^ 2 = 1 := by
        rw [norm_sq_vec3]; unfold e3 cross3 mkVec3 dot3 at *
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        nlinarith [he1_sq, he2_sq, he12,
          show (e1 1 * e2 2 - e1 2 * e2 1) ^ 2 + (e1 2 * e2 0 - e1 0 * e2 2) ^ 2 +
            (e1 0 * e2 1 - e1 1 * e2 0) ^ 2 =
            (e1 0 ^ 2 + e1 1 ^ 2 + e1 2 ^ 2) * (e2 0 ^ 2 + e2 1 ^ 2 + e2 2 ^ 2) -
            (e1 0 * e2 0 + e1 1 * e2 1 + e1 2 * e2 2) ^ 2 by ring]
      nlinarith [norm_nonneg e3]
    refine ⟨he1_norm, he2_norm, he3_norm, he12, ?_, ?_, rfl⟩
    · unfold dot3 e3 cross3 mkVec3; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    · unfold dot3 e3 cross3 mkVec3; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  obtain ⟨a1, a2, θ1, θ2, hR1, hR2, hR3⟩ := exists_two_rodrigues_onb_to_ey_negex_ez e1 e2 e3 honb
  -- Define `β = Real.arccos ‖v‖ ∈ [0, π/4]` and `α = π/4 - β ∈ [0, π/4]`.
  have hv_le1 : ‖v‖ ≤ 1 := by nlinarith [hnorm_vw, norm_nonneg v, sq_nonneg ‖w‖]
  have hv_ge_inv_sqrt2 : 1 / Real.sqrt 2 ≤ ‖v‖ := by
    have hsq : (1 / Real.sqrt 2) ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; nlinarith [hnorm_vw, hv_ge_w, norm_nonneg w]
    nlinarith [norm_nonneg v, Real.sqrt_nonneg 2]
  let β : ℝ := Real.arccos ‖v‖
  let α : ℝ := Real.pi / 4 - β
  have hβ_mem : β ∈ Set.Icc 0 (Real.pi / 4) := by
    refine ⟨Real.arccos_nonneg _, ?_⟩
    rw [← Real.arccos_cos (by positivity : (0 : ℝ) ≤ Real.pi / 4) (by linarith [Real.pi_pos])]
    refine Real.arccos_le_arccos ?_
    rw [Real.cos_pi_div_four]
    have : Real.sqrt 2 / 2 = 1 / Real.sqrt 2 := by
      field_simp [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2) |>.ne']
      exact Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    linarith
  have hα_mem : α ∈ Set.Icc 0 (Real.pi / 4) := ⟨by dsimp [α]; linarith [hβ_mem.2], by dsimp [α]; linarith [hβ_mem.1]⟩
  have hcosβ : Real.cos β = ‖v‖ := Real.cos_arccos (by linarith [hv_pos]) hv_le1
  have hsinβ : Real.sin β = ‖w‖ := by
    rw [Real.sin_arccos]
    have h1 : 1 - ‖v‖ ^ 2 = ‖w‖ ^ 2 := by linarith
    rw [h1, Real.sqrt_sq (norm_nonneg w)]
  have hequiv : IsSU2EquivSpin1 ψ (psiAlpha α) := by
    refine ⟨spinRot 2 a2.1 θ2 * spinRot 2 a1.1 θ1 * spinRot 2 ezS2.1 0, γ0 - Real.pi / 2,
      ⟨a2, a1, ezS2, θ2, θ1, 0, rfl⟩, ?_⟩
    -- Compute `(spinRot 2 a2 θ2 * spinRot 2 a1 θ1) *ᵥ (e^{iγ0} ψ) = cartToDicke (‖v‖ ey - i ‖w‖ ex)`.
    have hlin_rod : ∀ (a : Sphere2) (θ : ℝ) (c : ℝ) (u : Vec3),
        rodriguesVec a θ (c • u) = c • rodriguesVec a θ u := fun a θ c u ↦ by
      ext i; fin_cases i <;> (simp [rodriguesVec, cross3, dot3, mkVec3]; ring)
    have hz_rot : rodriguesC a2 θ2 (rodriguesC a1 θ1 z) =
        ![(-Complex.I * (‖w‖ : ℂ)), (‖v‖ : ℂ), 0] := by
      have hv_eq : v = ‖v‖ • e1 := by dsimp [e1]; rw [smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul]
      have hrod_v : rodriguesVec a2 θ2 (rodriguesVec a1 θ1 v) = ‖v‖ • eyS2.1 := by
        conv_lhs => rw [hv_eq]
        rw [hlin_rod, hlin_rod, hR1]
      have hrod_w : rodriguesVec a2 θ2 (rodriguesVec a1 θ1 w) = ‖w‖ • (-exS2.1) := by
        conv_lhs => rw [hw_eq]
        rw [hlin_rod, hlin_rod, hR2]
      have hrc1 : rodriguesC a1 θ1 z = fun i ↦ ((rodriguesVec a1 θ1 v i : ℝ) : ℂ) +
          Complex.I * ((rodriguesVec a1 θ1 w i : ℝ) : ℂ) := rfl
      have hrc2 : rodriguesC a2 θ2 (rodriguesC a1 θ1 z) = fun i ↦
          ((rodriguesVec a2 θ2 (rodriguesVec a1 θ1 v) i : ℝ) : ℂ) +
          Complex.I * ((rodriguesVec a2 θ2 (rodriguesVec a1 θ1 w) i : ℝ) : ℂ) := by
        funext i
        have hre : (WithLp.toLp 2 (fun k ↦ (rodriguesC a1 θ1 z k).re)) = rodriguesVec a1 θ1 v := by
          ext k; simp [hrc1]
        have him : (WithLp.toLp 2 (fun k ↦ (rodriguesC a1 θ1 z k).im)) = rodriguesVec a1 θ1 w := by
          ext k; simp [hrc1]
        change ((rodriguesVec a2 θ2 (WithLp.toLp 2 (fun k ↦ (rodriguesC a1 θ1 z k).re)) i : ℝ) : ℂ) +
            Complex.I * ((rodriguesVec a2 θ2 (WithLp.toLp 2 (fun k ↦ (rodriguesC a1 θ1 z k).im)) i : ℝ) : ℂ) = _
        rw [hre, him]
      rw [hrc2, hrod_v, hrod_w]
      funext i; fin_cases i <;> simp [exS2, eyS2, mkVec3]
    have hcart_z : cartToDicke z = Complex.exp (Complex.I * (γ0 : ℂ)) • ψ := by
      have h1 : cartToDicke z = Complex.exp (Complex.I * (γ0 : ℂ)) • cartToDicke z0 := by
        ext i; fin_cases i <;>
          simp [cartToDicke, z, PiLp.smul_apply, smul_eq_mul] <;> ring
      rw [h1, cartToDicke_dickeToCart]
    have hmul_eq : (spinRot 2 a2.1 θ2 * spinRot 2 a1.1 θ1 * spinRot 2 ezS2.1 0) *ᵥ (Complex.exp (Complex.I * (γ0 : ℂ)) • ψ).ofLp =
        (cartToDicke ![(-Complex.I * (‖w‖ : ℂ)), (‖v‖ : ℂ), 0]).ofLp := by
      rw [spinRot_zero, mul_one, ← Matrix.mulVec_mulVec, ← hcart_z,
        spinRot2_cartToDicke a1 θ1 z, spinRot2_cartToDicke a2 θ2 (rodriguesC a1 θ1 z), hz_rot]
    have hexp_split : Complex.exp (Complex.I * ((γ0 - Real.pi / 2 : ℝ) : ℂ)) =
        (-Complex.I) * Complex.exp (Complex.I * (γ0 : ℂ)) := by
      rw [show Complex.I * ((γ0 - Real.pi / 2 : ℝ) : ℂ) =
        -((Real.pi / 2 : ℂ) * Complex.I) + Complex.I * (γ0 : ℂ) by push_cast; ring,
        Complex.exp_add, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
    intro r
    have hr := congr_fun hmul_eq r
    have hlhs : Complex.exp (Complex.I * ((γ0 - Real.pi / 2 : ℝ) : ℂ)) *
        ∑ c : Fin 3, (spinRot 2 a2.1 θ2 * spinRot 2 a1.1 θ1 * spinRot 2 ezS2.1 0) r c * ψ c =
        (-Complex.I) * ((spinRot 2 a2.1 θ2 * spinRot 2 a1.1 θ1 * spinRot 2 ezS2.1 0) *ᵥ
          (Complex.exp (Complex.I * (γ0 : ℂ)) • ψ).ofLp) r := by
      rw [hexp_split, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ by simp only [PiLp.smul_apply, smul_eq_mul]; ring
    rw [hlhs, hr]
    have hsin_α : Real.sin α = (‖v‖ - ‖w‖) / Real.sqrt 2 := by
      dsimp [α]; rw [Real.sin_sub, Real.sin_pi_div_four, Real.cos_pi_div_four, hcosβ, hsinβ]
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
      field_simp [hne]; rw [hsq]
    have hcos_α : Real.cos α = (‖v‖ + ‖w‖) / Real.sqrt 2 := by
      dsimp [α]; rw [Real.cos_sub, Real.sin_pi_div_four, Real.cos_pi_div_four, hcosβ, hsinβ]
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
      field_simp [hne]; rw [hsq]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    fin_cases r
    · simp only [cartToDicke, psiAlpha, dickeBasis, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ↓reduceIte,
        show (0 : Fin 3) ≠ 2 by decide, mul_zero, zero_add, mul_one, hsin_α]
      push_cast; linear_combination ((‖v‖ : ℂ) / (Real.sqrt 2 : ℂ) - (‖w‖ : ℂ) / (Real.sqrt 2 : ℂ)) * (-hI2)
    · simp [cartToDicke, psiAlpha, dickeBasis]
    · simp only [cartToDicke, psiAlpha, dickeBasis, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ↓reduceIte,
        show (2 : Fin 3) ≠ 0 by decide, mul_zero, add_zero, mul_one, hcos_α]
      push_cast; linear_combination ((‖v‖ : ℂ) / (Real.sqrt 2 : ℂ) + (‖w‖ : ℂ) / (Real.sqrt 2 : ℂ)) * (-hI2)
  -- Step 2: Uniqueness via Bloch vector squared norm `cos²(2α)`.
  refine ⟨α, ⟨hα_mem, hequiv⟩, ?_⟩
  rintro α' ⟨hα'_mem, hequiv'⟩
  have hinv := (bloch_norm_sq_eq_of_isSU2EquivSpin1 hequiv).symm.trans
    (bloch_norm_sq_eq_of_isSU2EquivSpin1 hequiv')
  rw [bloch_psiAlpha α, bloch_psiAlpha α'] at hinv
  have hc1 : 0 ≤ Real.cos (2 * α) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hα_mem.1, Real.pi_pos], by linarith [hα_mem.2]⟩
  have hc2 : 0 ≤ Real.cos (2 * α') := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hα'_mem.1, Real.pi_pos], by linarith [hα'_mem.2]⟩
  have hcos_eq : Real.cos (2 * α) = Real.cos (2 * α') := by nlinarith
  have h2eq : 2 * α = 2 * α' :=
    Real.injOn_cos ⟨by linarith [hα_mem.1], by linarith [hα_mem.2, Real.pi_pos]⟩
      ⟨by linarith [hα'_mem.1], by linarith [hα'_mem.2, Real.pi_pos]⟩ hcos_eq
  linarith

end Hudson
