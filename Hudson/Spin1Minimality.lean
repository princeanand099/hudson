/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import ChallengeDefs

/-!
# Spin-1 Coherent-State Minimality (Section 6)

This module proves:
1. `lemma_6_2_azimuthal_functional`: sign decomposition, convexity in `A`, monotonicity in `B`,
   closed form, and quadratic lower bound `(B - x)² / (π B)` for `Φ(A, B)`.
2. `lemma_6_1_spin1_normal_form`: `SO(3)` Cartesian normal form and explicit Wigner expansion.
3. `theorem_1_3_spin1_coherent_minimality`: exact global lower bound `N_W(ψ) ≥ spin1MinNegativity`
   with equality iff `IsSpin1Coherent ψ`.
-/

open scoped BigOperators

namespace Hudson

/-! ### 1. Azimuthal Negativity Functional (Lemma 6.2) -/

lemma phiAzimuthal_eq_cos (A B : ℝ) :
    phiAzimuthal A B =
      (1 / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi), max (-A - B * Real.cos t) 0 := by
  unfold phiAzimuthal
  congr 1
  have h1 := intervalIntegral.integral_comp_mul_left (f := fun t ↦ max (-A - B * Real.cos t) 0)
    (a := (0 : ℝ)) (b := 2 * Real.pi) (c := (2 : ℝ)) (by norm_num)
  have hper : Function.Periodic (fun t ↦ max (-A - B * Real.cos t) 0) (2 * Real.pi) := by
    intro t; simp [Real.cos_add_two_pi]
  have h2 : ∫ t in (0 : ℝ)..(4 * Real.pi), max (-A - B * Real.cos t) 0 =
      2 * ∫ t in (0 : ℝ)..(2 * Real.pi), max (-A - B * Real.cos t) 0 := by
    have hcont : Continuous (fun t ↦ max (-A - B * Real.cos t) 0) :=
      (continuous_const.sub (continuous_const.mul Real.continuous_cos)).max continuous_const
    rw [show (4 * Real.pi : ℝ) = 2 * Real.pi + 2 * Real.pi by ring]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 (2 * Real.pi))
      (hcont.intervalIntegrable (2 * Real.pi) (2 * Real.pi + 2 * Real.pi))]
    have hshift : ∫ t in (2 * Real.pi)..(2 * Real.pi + 2 * Real.pi), max (-A - B * Real.cos t) 0 =
        ∫ t in (0 : ℝ)..(2 * Real.pi), max (-A - B * Real.cos t) 0 := by
      have := hper.intervalIntegral_add_eq (t := 0) (s := 2 * Real.pi)
      simpa using this.symm
    rw [hshift]
    ring
  rw [show (2 : ℝ) * (2 * Real.pi) = 4 * Real.pi by ring, mul_zero] at h1
  rw [h2, smul_eq_mul] at h1
  linarith

/-- Part (i) of Lemma 6.2: `Φ(A, B) = max(-A, 0) + Φ(|A|, B)`. -/
lemma phiAzimuthal_sign_decomp (A B : ℝ) :
    phiAzimuthal A B = max (-A) 0 + phiAzimuthal |A| B := by
  by_cases hA : 0 ≤ A
  · rw [abs_of_nonneg hA, max_eq_right (by linarith), zero_add]
  · push Not at hA
    rw [abs_of_neg hA, max_eq_left (by linarith)]
    rw [phiAzimuthal_eq_cos A B, phiAzimuthal_eq_cos (-A) B]
    have hpt : ∀ t : ℝ, max (-A - B * Real.cos t) 0 =
        (-A - B * Real.cos t) + max (A + B * Real.cos t) 0 := by
      intro t
      by_cases h : 0 ≤ -A - B * Real.cos t
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    simp_rw [hpt]
    have hc1 : Continuous (fun t : ℝ ↦ -A - B * Real.cos t) :=
      continuous_const.sub (continuous_const.mul Real.continuous_cos)
    have hc2 : Continuous (fun t : ℝ ↦ max (A + B * Real.cos t) 0) :=
      (continuous_const.add (continuous_const.mul Real.continuous_cos)).max continuous_const
    rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
    have hcos : ∫ t in (0 : ℝ)..(2 * Real.pi), (-A - B * Real.cos t) = (-A) * (2 * Real.pi) := by
      have hsub := intervalIntegral.integral_sub
        (μ := MeasureTheory.volume)
        (f := fun _ : ℝ ↦ -A) (g := fun t : ℝ ↦ B * Real.cos t)
        (a := (0 : ℝ)) (b := 2 * Real.pi)
        (continuous_const.intervalIntegrable _ _)
        ((continuous_const.mul Real.continuous_cos).intervalIntegrable _ _)
      rw [hsub, intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        integral_cos]
      simp [Real.sin_two_pi]
      ring
    have hshift : ∫ t in (0 : ℝ)..(2 * Real.pi), max (A + B * Real.cos t) 0 =
        ∫ t in (0 : ℝ)..(2 * Real.pi), max (-(-A) - B * Real.cos t) 0 := by
      have hper : Function.Periodic (fun t ↦ max (A + B * Real.cos t) 0) (2 * Real.pi) := by
        intro t; simp [Real.cos_add_two_pi]
      have h1 := hper.intervalIntegral_add_eq (t := 0) (s := Real.pi)
      have h2 := intervalIntegral.integral_comp_add_right
        (f := fun t ↦ max (A + B * Real.cos t) 0) (a := (0 : ℝ)) (b := 2 * Real.pi) Real.pi
      have heq : ∀ t : ℝ, max (A + B * Real.cos (t + Real.pi)) 0 =
          max (-(-A) - B * Real.cos t) 0 := by
        intro t; rw [Real.cos_add_pi]; ring_nf
      simp_rw [heq] at h2
      rw [zero_add, add_comm (2 * Real.pi) Real.pi] at h2
      rw [zero_add] at h1
      linarith
    rw [hcos, hshift, mul_add]
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    congr 1
    field_simp [hpi]

/-- Part (ii)(a) of Lemma 6.2: `A ↦ Φ(A, B)` is convex on `ℝ`. -/
lemma phiAzimuthal_convex (B : ℝ) :
    ConvexOn ℝ Set.univ (fun A ↦ phiAzimuthal A B) := by
  refine ⟨convex_univ, fun A1 _ A2 _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  unfold phiAzimuthal
  have hpi_nonneg : 0 ≤ 1 / (2 * Real.pi) := by positivity
  have hcont : ∀ A : ℝ, Continuous (fun φ : ℝ ↦ max (-A - B * Real.cos (2 * φ)) 0) := fun A ↦
    (continuous_const.sub (continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).max continuous_const
  rw [← mul_assoc a, mul_comm a (1 / (2 * Real.pi)), mul_assoc (1 / (2 * Real.pi)),
    ← mul_assoc b, mul_comm b (1 / (2 * Real.pi)), mul_assoc (1 / (2 * Real.pi)),
    ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hpi_nonneg
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((hcont A1).const_mul a |>.intervalIntegrable _ _)
      ((hcont A2).const_mul b |>.intervalIntegrable _ _)]
  refine intervalIntegral.integral_mono_on (by positivity)
    ((hcont (a * A1 + b * A2)).intervalIntegrable _ _)
    (((hcont A1).const_mul a |>.add ((hcont A2).const_mul b)).intervalIntegrable _ _) fun φ _ ↦ ?_
  have hlin : -(a * A1 + b * A2) - B * Real.cos (2 * φ) =
      a * (-A1 - B * Real.cos (2 * φ)) + b * (-A2 - B * Real.cos (2 * φ)) := by
    have : (a + b) * (B * Real.cos (2 * φ)) = B * Real.cos (2 * φ) := by rw [hab, one_mul]
    linarith
  rw [hlin]
  refine max_le ?_ (add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _)))
  exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
    (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)

/-- Part (iii) closed form: for `B > 0` and `x ∈ [0, B]`,
`Φ(x, B) = (1 / π) (√(B² - x²) - x arccos(x / B))`. -/
lemma phiAzimuthal_closed_form {x B : ℝ} (hB : 0 < B) (hx : x ∈ Set.Icc 0 B) :
    phiAzimuthal x B = (1 / Real.pi) * (Real.sqrt (B ^ 2 - x ^ 2) - x * Real.arccos (x / B)) := by
  rw [phiAzimuthal_eq_cos]
  set t : ℝ := x / B
  have ht0 : 0 ≤ t := div_nonneg hx.1 hB.le
  have ht1 : t ≤ 1 := (div_le_one hB).mpr hx.2
  have hcos_shift : ∫ s in (0 : ℝ)..(2 * Real.pi), max (-x - B * Real.cos s) 0 =
      ∫ u in (-Real.pi)..Real.pi, max (B * (Real.cos u - t)) 0 := by
    have h2 := intervalIntegral.integral_comp_add_right
      (f := fun s ↦ max (-x - B * Real.cos s) 0) (a := -Real.pi) (b := Real.pi) Real.pi
    have hsub : ∀ u : ℝ, max (-x - B * Real.cos (u + Real.pi)) 0 =
        max (B * (Real.cos u - t)) 0 := by
      intro u
      rw [Real.cos_add_pi]
      congr 1
      dsimp [t]
      field_simp [hB.ne']
      ring
    simp_rw [hsub] at h2
    rw [show -Real.pi + Real.pi = (0 : ℝ) by ring,
      show Real.pi + Real.pi = 2 * Real.pi by ring] at h2
    exact h2.symm
  rw [hcos_shift]
  set θ : ℝ := Real.arccos t
  have hθ0 : 0 ≤ θ := Real.arccos_nonneg t
  have hθpi : θ ≤ Real.pi := Real.arccos_le_pi t
  have hcont : Continuous (fun u : ℝ ↦ max (B * (Real.cos u - t)) 0) :=
    (continuous_const.mul (Real.continuous_cos.sub continuous_const)).max continuous_const
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (-Real.pi) (-θ))
    (hcont.intervalIntegrable (-θ) Real.pi)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (-θ) θ)
    (hcont.intervalIntegrable θ Real.pi)]
  have hleft : ∫ u in (-Real.pi)..(-θ), max (B * (Real.cos u - t)) 0 = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun u hu ↦ ?_]
    · simp
    · rw [Set.uIcc_of_le (by linarith)] at hu
      have hcos_le : Real.cos u ≤ t := by
        have h1 : Real.cos (-u) ≤ Real.cos θ :=
          Real.strictAntiOn_cos.antitoneOn ⟨hθ0, hθpi⟩
            ⟨by linarith [hθ0, hu.2], by linarith [hu.1]⟩ (by linarith [hu.2])
        rw [Real.cos_neg, Real.cos_arccos (by linarith) ht1] at h1
        exact h1
      exact max_eq_right (mul_nonpos_of_nonneg_of_nonpos hB.le (sub_nonpos.mpr hcos_le))
  have hright : ∫ u in θ..Real.pi, max (B * (Real.cos u - t)) 0 = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun u hu ↦ ?_]
    · simp
    · rw [Set.uIcc_of_le hθpi] at hu
      have hcos_le : Real.cos u ≤ t := by
        have h1 : Real.cos u ≤ Real.cos θ :=
          Real.strictAntiOn_cos.antitoneOn ⟨hθ0, hθpi⟩ ⟨by linarith [hθ0, hu.1], hu.2⟩ hu.1
        rw [Real.cos_arccos (by linarith) ht1] at h1
        exact h1
      exact max_eq_right (mul_nonpos_of_nonneg_of_nonpos hB.le (sub_nonpos.mpr hcos_le))
  have hmid : ∫ u in (-θ)..θ, max (B * (Real.cos u - t)) 0 =
      ∫ u in (-θ)..θ, B * (Real.cos u - t) := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le (by linarith)] at hu
    have hcos_ge : t ≤ Real.cos u := by
      have habs : |u| ≤ θ := abs_le.mpr hu
      have h1 : Real.cos θ ≤ Real.cos |u| :=
        Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg u, by linarith⟩ ⟨hθ0, hθpi⟩ habs
      rw [Real.cos_abs, Real.cos_arccos (by linarith) ht1] at h1
      exact h1
    exact max_eq_left (mul_nonneg hB.le (sub_nonneg.mpr hcos_ge))
  rw [hleft, hright, hmid, zero_add, add_zero, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (Real.continuous_cos.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _),
    integral_cos, intervalIntegral.integral_const, Real.sin_neg]
  have hsinθ : Real.sin θ = Real.sqrt (1 - t ^ 2) := Real.sin_arccos t
  have hsqrt : B * Real.sqrt (1 - t ^ 2) = Real.sqrt (B ^ 2 - x ^ 2) := by
    rw [← Real.sqrt_sq hB.le, ← Real.sqrt_mul (sq_nonneg B)]
    congr 1
    dsimp [t]
    rw [Real.sq_sqrt (sq_nonneg B)]
    field_simp [hB.ne']
  have hBt : B * t = x := mul_div_cancel₀ x hB.ne'
  rw [hsinθ, smul_eq_mul]
  calc (1 / (2 * Real.pi)) * (B * (Real.sqrt (1 - t ^ 2) - -Real.sqrt (1 - t ^ 2) - (θ - -θ) * t))
      = (1 / Real.pi) * (B * Real.sqrt (1 - t ^ 2) - (B * t) * θ) := by ring
    _ = (1 / Real.pi) * (Real.sqrt (B ^ 2 - x ^ 2) - x * Real.arccos (x / B)) := by
        rw [hsqrt, hBt]

/-- Elementary calculus inequality on `[0, 1]`: `√(1 - t²) - t arccos t ≥ (1 - t)²`. -/
lemma sqrt_sub_mul_arccos_ge_sq (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) ^ 2 ≤ Real.sqrt (1 - t ^ 2) - t * Real.arccos t := by
  let g : ℝ → ℝ := fun u ↦ Real.sqrt (1 - u ^ 2) - u * Real.arccos u - (1 - u) ^ 2
  suffices h : 0 ≤ g t by dsimp [g] at h; linarith
  by_cases ht0 : t = 0
  · subst ht0; simp [g]
  by_cases ht1 : t = 1
  · subst ht1; simp [g]
  have hg0 : g 0 = 0 := by simp [g]
  have hg1 : g 1 = 0 := by simp [g]
  have hg_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt g (-Real.arccos u + 2 * (1 - u)) u := by
    intro u hu
    have h1mu : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    have hsqrt_ne : Real.sqrt (1 - u ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1mu).ne'
    have hd_sqrt : HasDerivAt (fun x ↦ Real.sqrt (1 - x ^ 2))
        ((-u) / Real.sqrt (1 - u ^ 2)) u := by
      have h1 : HasDerivAt (fun x ↦ 1 - x ^ 2) (-2 * u) u := by
        have h := (hasDerivAt_pow 2 u).const_sub (1 : ℝ)
        convert h using 1; ring
      have h2 := h1.sqrt h1mu.ne'
      convert h2 using 1
      field_simp [hsqrt_ne]
    have hd_arccos : HasDerivAt Real.arccos (-(1 / Real.sqrt (1 - u ^ 2))) u := by
      have := Real.hasDerivAt_arccos (by linarith [hu.1] : u ≠ -1) (by linarith [hu.2] : u ≠ 1)
      simpa [neg_div] using this
    have hd_prod : HasDerivAt (fun x ↦ x * Real.arccos x)
        (Real.arccos u - u / Real.sqrt (1 - u ^ 2)) u := by
      have h := (hasDerivAt_id' u).mul hd_arccos
      convert h using 1
      ring
    have hd_sq : HasDerivAt (fun x ↦ (1 - x) ^ 2) (-2 * (1 - u)) u := by
      have h1 : HasDerivAt (fun x ↦ 1 - x) (-1) u := by
        have h := (hasDerivAt_id' u).const_sub (1 : ℝ)
        exact h
      have h2 := h1.pow 2
      convert h2 using 1
      ring
    have htot := (hd_sqrt.sub hd_prod).sub hd_sq
    convert htot using 1
    ring
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := by
    refine (((Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).sub
      (continuous_id.mul Real.continuous_arccos)).sub
      ((continuous_const.sub continuous_id).pow 2)).continuousOn
  let g' : ℝ → ℝ := fun u ↦ -Real.arccos u + 2 * (1 - u)
  have hg'_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt g' (1 / Real.sqrt (1 - u ^ 2) - 2) u := by
    intro u hu
    have h1 : HasDerivAt Real.arccos (-(1 / Real.sqrt (1 - u ^ 2))) u := by
      have := Real.hasDerivAt_arccos (by linarith [hu.1] : u ≠ -1) (by linarith [hu.2] : u ≠ 1)
      simpa [neg_div] using this
    have h2 : HasDerivAt (fun x ↦ 2 * (1 - x)) (-2) u := by
      have h := ((hasDerivAt_id' u).const_sub (1 : ℝ)).const_mul 2
      convert h using 1; norm_num
    have h := h1.neg.add h2
    convert h using 1; ring
  have hg'_cont : ContinuousOn g' (Set.Icc 0 1) :=
    (Real.continuous_arccos.neg.add (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn
  by_contra hneg
  push Not at hneg
  obtain ⟨c, hc_mem, hc_min⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one) hg_cont
  have hgc_neg : g c < 0 := lt_of_le_of_lt (hc_min ht) hneg
  have hc_ne0 : c ≠ 0 := fun h ↦ by rw [h, hg0] at hgc_neg; exact lt_irrefl _ hgc_neg
  have hc_ne1 : c ≠ 1 := fun h ↦ by rw [h, hg1] at hgc_neg; exact lt_irrefl _ hgc_neg
  have hc_Ioo : c ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hc_mem.1 (Ne.symm hc_ne0), lt_of_le_of_ne hc_mem.2 hc_ne1⟩
  have hgc'_zero : g' c = 0 := by
    have hloc : IsLocalMin g c := hc_min.isLocalMin (Icc_mem_nhds hc_Ioo.1 hc_Ioo.2)
    have hd0 : deriv g c = 0 := hloc.deriv_eq_zero
    have hd1 : deriv g c = g' c := (hg_deriv c hc_Ioo).deriv
    linarith
  set s3 : ℝ := Real.sqrt 3 / 2
  have hs3_pos : 0 < s3 := by positivity
  have hs3_lt1 : s3 < 1 := by
    have : Real.sqrt 3 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    dsimp [s3]; linarith
  have hs3_sq : s3 ^ 2 = 3 / 4 := by
    dsimp [s3]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hg'_anti : StrictAntiOn g' (Set.Icc 0 s3) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 s3)
      (hg'_cont.mono fun x hx ↦ ⟨hx.1, hx.2.trans hs3_lt1.le⟩) ?_
    intro x hx
    rw [interior_Icc] at hx
    have hx_Ioo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans hs3_lt1⟩
    rw [(hg'_deriv x hx_Ioo).deriv]
    have h1mx : (1 / 4 : ℝ) < 1 - x ^ 2 := by
      have hx2 : x ^ 2 < 3 / 4 := by nlinarith [hx.1, hx.2, hs3_sq]
      linarith
    have hsqrt_gt : (1 / 2 : ℝ) < Real.sqrt (1 - x ^ 2) := by
      rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by norm_num]
      exact Real.sqrt_lt_sqrt (by norm_num) h1mx
    have hdiv_lt : 1 / Real.sqrt (1 - x ^ 2) < 2 := by
      rw [div_lt_iff₀ (by linarith)]; linarith
    linarith
  have hg'_mono : StrictMonoOn g' (Set.Icc s3 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc s3 1)
      (hg'_cont.mono fun x hx ↦ ⟨hs3_pos.le.trans hx.1, hx.2⟩) ?_
    intro x hx
    rw [interior_Icc] at hx
    have hx_Ioo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hs3_pos.trans hx.1, hx.2⟩
    rw [(hg'_deriv x hx_Ioo).deriv]
    have h1mx_pos : 0 < 1 - x ^ 2 := by nlinarith [hx_Ioo.1, hx_Ioo.2]
    have h1mx_lt : 1 - x ^ 2 < 1 / 4 := by
      have hx2 : 3 / 4 < x ^ 2 := by nlinarith [hs3_pos, hx.1, hs3_sq]
      linarith
    have hsqrt_lt : Real.sqrt (1 - x ^ 2) < 1 / 2 := by
      rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by norm_num]
      exact Real.sqrt_lt_sqrt h1mx_pos.le h1mx_lt
    have hdiv_gt : 2 < 1 / Real.sqrt (1 - x ^ 2) := by
      rw [lt_div_iff₀ (Real.sqrt_pos.mpr h1mx_pos)]; linarith
    linarith
  have hg'1 : g' 1 = 0 := by simp [g']
  have hc_lt_s3 : c < s3 := by
    by_contra hge
    push Not at hge
    have hlt : g' c < g' 1 := hg'_mono ⟨hge, hc_Ioo.2.le⟩ ⟨hs3_lt1.le, le_rfl⟩ hc_Ioo.2
    linarith [hgc'_zero, hg'1]
  have hg_mono : MonotoneOn g (Set.Icc 0 c) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 c)
      (hg_cont.mono fun x hx ↦ ⟨hx.1, hx.2.trans hc_Ioo.2.le⟩)
      (fun x hx ↦ by
        rw [interior_Icc] at hx
        exact (hg_deriv x ⟨hx.1, hx.2.trans hc_Ioo.2⟩).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [(hg_deriv x ⟨hx.1, hx.2.trans hc_Ioo.2⟩).deriv]
    have hgt : g' c < g' x :=
      hg'_anti ⟨hx.1.le, hx.2.le.trans hc_lt_s3.le⟩ ⟨hc_Ioo.1.le, hc_lt_s3.le⟩ hx.2
    linarith [hgc'_zero]
  have hgc_ge : g 0 ≤ g c := hg_mono ⟨le_rfl, hc_Ioo.1.le⟩ ⟨hc_Ioo.1.le, le_rfl⟩ hc_Ioo.1.le
  linarith [hg0, hgc_neg]

/-- Part (iii) quadratic lower bound: for `B > 0` and `x ∈ [0, B]`,
`Φ(x, B) ≥ (B - x)² / (π B)`. -/
lemma phiAzimuthal_quadratic_lb {x B : ℝ} (hB : 0 < B) (hx : x ∈ Set.Icc 0 B) :
    (B - x) ^ 2 / (Real.pi * B) ≤ phiAzimuthal x B := by
  rw [phiAzimuthal_closed_form hB hx]
  set t : ℝ := x / B
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg hx.1 hB.le, (div_le_one hB).mpr hx.2⟩
  have hkey := sqrt_sub_mul_arccos_ge_sq t ht
  have hsqrt : B * Real.sqrt (1 - t ^ 2) = Real.sqrt (B ^ 2 - x ^ 2) := by
    rw [← Real.sqrt_sq hB.le, ← Real.sqrt_mul (sq_nonneg B)]
    congr 1; dsimp [t]; rw [Real.sq_sqrt (sq_nonneg B)]; field_simp [hB.ne']
  have hBt : B * t = x := mul_div_cancel₀ x hB.ne'
  have hmul : B * (1 - t) ^ 2 ≤ Real.sqrt (B ^ 2 - x ^ 2) - x * Real.arccos (x / B) := by
    have h1 := mul_le_mul_of_nonneg_left hkey hB.le
    calc B * (1 - t) ^ 2 ≤ B * (Real.sqrt (1 - t ^ 2) - t * Real.arccos t) := h1
      _ = B * Real.sqrt (1 - t ^ 2) - (B * t) * Real.arccos t := by ring
      _ = Real.sqrt (B ^ 2 - x ^ 2) - x * Real.arccos (x / B) := by rw [hsqrt, hBt]
  have hBsq : B * (1 - t) ^ 2 = (B - x) ^ 2 / B := by
    dsimp [t]; field_simp [hB.ne']
  rw [hBsq] at hmul
  calc (B - x) ^ 2 / (Real.pi * B)
      = (1 / Real.pi) * ((B - x) ^ 2 / B) := by ring
    _ ≤ (1 / Real.pi) * (Real.sqrt (B ^ 2 - x ^ 2) - x * Real.arccos (x / B)) :=
        mul_le_mul_of_nonneg_left hmul (by positivity)

/-- Part (ii)(b) of Lemma 6.2: `B ↦ Φ(A, B)` is nondecreasing on `[0, ∞)`. -/
lemma phiAzimuthal_monotone_B (A : ℝ) :
    MonotoneOn (fun B ↦ phiAzimuthal A B) (Set.Ici 0) := by
  intro B1 hB1 B2 hB2 hle
  have hB1_nn : 0 ≤ B1 := hB1
  dsimp only
  rw [phiAzimuthal_sign_decomp A B1, phiAzimuthal_sign_decomp A B2]
  refine add_le_add (le_refl (max (-A) 0)) ?_
  set x : ℝ := |A|
  have hx0 : 0 ≤ x := abs_nonneg A
  by_cases hB1_le_x : B1 ≤ x
  · have h0 : phiAzimuthal x B1 = 0 := by
      unfold phiAzimuthal
      have hint : ∫ φ in (0 : ℝ)..(2 * Real.pi), max (-x - B1 * Real.cos (2 * φ)) 0 = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun φ _ ↦ ?_]
        · simp
        · have hcos : -1 ≤ Real.cos (2 * φ) := Real.neg_one_le_cos _
          have hnonpos : -x - B1 * Real.cos (2 * φ) ≤ 0 := by nlinarith [hB1_nn, hB1_le_x, hcos]
          exact max_eq_right hnonpos
      rw [hint, mul_zero]
    rw [h0]
    unfold phiAzimuthal
    refine mul_nonneg (by positivity) ?_
    exact intervalIntegral.integral_nonneg (by positivity) fun φ _ ↦ le_max_right _ _
  · push Not at hB1_le_x
    have hB1_pos : 0 < B1 := lt_of_le_of_lt hx0 hB1_le_x
    let F : ℝ → ℝ := fun B ↦ (1 / Real.pi) * (Real.sqrt (B ^ 2 - x ^ 2) - x * Real.arccos (x / B))
    have hF_eq : ∀ B ∈ Set.Icc B1 B2, phiAzimuthal x B = F B := fun B hB ↦
      phiAzimuthal_closed_form (lt_of_lt_of_le hB1_pos hB.1) ⟨hx0, le_trans hB1_le_x.le hB.1⟩
    rw [hF_eq B1 ⟨le_rfl, hle⟩, hF_eq B2 ⟨hle, le_rfl⟩]
    have hF_deriv_all : ∀ B ∈ Set.Ioo B1 B2,
        HasDerivAt F ((1 / Real.pi) * (Real.sqrt (B ^ 2 - x ^ 2) / B)) B := by
      intro B hB
      have hBpos : 0 < B := lt_trans hB1_pos hB.1
      have hxltB : x < B := lt_trans hB1_le_x hB.1
      have hB2mx2 : 0 < B ^ 2 - x ^ 2 := by nlinarith [hx0, hxltB]
      have hd1 : HasDerivAt (fun b ↦ Real.sqrt (b ^ 2 - x ^ 2))
          (B / Real.sqrt (B ^ 2 - x ^ 2)) B := by
        have hsq : HasDerivAt (fun b ↦ b ^ 2 - x ^ 2) (2 * B) B := by
          simpa using (hasDerivAt_pow 2 B).sub_const (x ^ 2)
        have h := hsq.sqrt hB2mx2.ne'
        convert h using 1
        field_simp [(Real.sqrt_pos.mpr hB2mx2).ne']
      have hd2 : HasDerivAt (fun b ↦ x * Real.arccos (x / b))
          (x ^ 2 / (B * Real.sqrt (B ^ 2 - x ^ 2))) B := by
        have hdiv : HasDerivAt (fun b ↦ x / b) (-x / B ^ 2) B := by
          have h := (hasDerivAt_const B x).div (hasDerivAt_id' B) hBpos.ne'
          change HasDerivAt (fun b ↦ x / b) _ B at h
          convert h using 1
          ring
        have hlt1 : x / B < 1 := (div_lt_one hBpos).mpr hxltB
        have hgt_m1 : -1 < x / B := by
          have : 0 ≤ x / B := div_nonneg hx0 hBpos.le
          linarith
        have harc := (Real.hasDerivAt_arccos hgt_m1.ne' hlt1.ne).comp B hdiv
        have hmul := harc.const_mul x
        change HasDerivAt (fun b ↦ x * Real.arccos (x / b)) _ B at hmul
        convert hmul using 1
        have hsq_eq : Real.sqrt (1 - (x / B) ^ 2) = Real.sqrt (B ^ 2 - x ^ 2) / B := by
          rw [eq_div_iff hBpos.ne']
          have h1 : 0 ≤ 1 - (x / B) ^ 2 := by
            have : (x / B) ^ 2 < 1 := by nlinarith [div_nonneg hx0 hBpos.le, hlt1]
            linarith
          conv_lhs => arg 2; rw [← Real.sqrt_sq hBpos.le]
          rw [← Real.sqrt_mul h1]
          congr 1; field_simp [hBpos.ne']
        rw [hsq_eq]
        field_simp [hBpos.ne', (Real.sqrt_pos.mpr hB2mx2).ne']
        ring
      have h := (hd1.sub hd2).const_mul (1 / Real.pi)
      convert h using 1
      have hsq_pos : Real.sqrt (B ^ 2 - x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hB2mx2).ne'
      field_simp [hBpos.ne', hsq_pos]
      rw [Real.sq_sqrt hB2mx2.le]
    have hF_mono : MonotoneOn F (Set.Icc B1 B2) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc B1 B2) ?_ ?_ ?_
      · refine ContinuousOn.mul continuousOn_const ?_
        refine ContinuousOn.sub
          (Real.continuous_sqrt.comp_continuousOn
            ((continuous_pow 2).sub continuous_const).continuousOn)
          (continuousOn_const.mul (Real.continuous_arccos.comp_continuousOn
            (continuousOn_const.div continuousOn_id (fun B hB ↦ (lt_of_lt_of_le hB1_pos hB.1).ne'))))
      · intro B hB
        rw [interior_Icc] at hB
        exact (hF_deriv_all B hB).differentiableAt.differentiableWithinAt
      · intro B hB
        rw [interior_Icc] at hB
        rw [(hF_deriv_all B hB).deriv]
        have hBpos : 0 < B := lt_trans hB1_pos hB.1
        positivity
    exact hF_mono ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle

/-- **Lemma 6.2 (Decomposition and Lower Bound for Φ)** (Section 6.1, Eqs. (6.7)–(6.8)). -/
theorem lemma_6_2_azimuthal_functional :
    (∀ A B : ℝ, 0 ≤ B → phiAzimuthal A B = max (-A) 0 + phiAzimuthal |A| B) ∧
    (∀ B : ℝ, 0 ≤ B → ConvexOn ℝ Set.univ (fun A ↦ phiAzimuthal A B)) ∧
    (∀ A : ℝ, MonotoneOn (fun B ↦ phiAzimuthal A B) (Set.Ici 0)) ∧
    (∀ x B : ℝ, 0 < B → x ∈ Set.Icc 0 B →
      phiAzimuthal x B = (1 / Real.pi) * (Real.sqrt (B ^ 2 - x ^ 2) - x * Real.arccos (x / B)) ∧
      phiAzimuthal x B ≥ (B - x) ^ 2 / (Real.pi * B)) :=
  ⟨fun A B _ ↦ phiAzimuthal_sign_decomp A B,
   fun B _ ↦ phiAzimuthal_convex B,
   fun A ↦ phiAzimuthal_monotone_B A,
   fun x B hB hx ↦ ⟨phiAzimuthal_closed_form hB hx, phiAzimuthal_quadratic_lb hB hx⟩⟩

end Hudson
