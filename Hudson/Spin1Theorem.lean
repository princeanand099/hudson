/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import ChallengeDefs
import Hudson.Basic
import Hudson.RotHelpers
import Hudson.SphereIntegral
import Hudson.Kernels
import Hudson.KernelsProp22
import Hudson.Spin1Minimality
import Hudson.Spin1NormalForm
import Hudson.SphericalHudson

/-!
# Spin-1 Coherent-State Minimality (Theorem 1.3, Section 6.2)

Proves `theorem_1_3_spin1_coherent_minimality`:
for every unit vector `ψ ∈ ℋ₁`, `wignerNegativity canonicalSpin1Kernel ψ ≥ spin1MinNegativity`,
with equality if and only if `IsSpin1Coherent ψ`.
-/

open scoped Matrix ComplexConjugate BigOperators

namespace Hudson

/-! ### 1. Numerical Bounds on `√10`, `√2`, `π`, and Exact `s = 0` Value -/

private lemma sqrt10_bounds : (3.1622 : ℝ) < Real.sqrt 10 ∧ Real.sqrt 10 < 3.1623 := by
  constructor
  · have h : (3.1622 : ℝ) ^ 2 < 10 := by norm_num
    have h2 : (3.1622 : ℝ) ^ 2 < Real.sqrt 10 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; exact h
    nlinarith [Real.sqrt_nonneg 10]
  · have h : (10 : ℝ) < (3.1623 : ℝ) ^ 2 := by norm_num
    have h2 : Real.sqrt 10 ^ 2 < (3.1623 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; exact h
    nlinarith [Real.sqrt_nonneg 10]

private lemma sqrt2_bounds : (1.4142 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 1.4143 := by
  constructor
  · have h : (1.4142 : ℝ) ^ 2 < Real.sqrt 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  · have h : Real.sqrt 2 ^ 2 < (1.4143 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]

private lemma pi_lt_31416 : Real.pi < 3.1416 := by
  have := Real.pi_lt_d4
  linarith

/-- Express `wignerNegativity canonicalSpin1Kernel (psiAlpha α)` as `(3/2) ∫_{-1}^1 Φ(A_s(u), B_s(u)) du`. -/
lemma spin1_negativity_eq_phi_integral (α : ℝ) (hα : α ∈ Set.Icc 0 (Real.pi / 4)) :
    wignerNegativity canonicalSpin1Kernel (psiAlpha α) =
      (3 / 2 : ℝ) * ∫ u in (-1 : ℝ)..1,
        phiAzimuthal (spin1A (Real.sin (2 * α)) u) (spin1B (Real.sin (2 * α)) u) := by
  unfold wignerNegativity sphereMuIntegral sphereNormIntegral
  have hcongr : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
        max (-wignerPureReal canonicalSpin1Kernel (psiAlpha α) (spherePtS2 u φ)) 0) =
      (2 * Real.pi) * phiAzimuthal (spin1A (Real.sin (2 * α)) u) (spin1B (Real.sin (2 * α)) u) := by
    intro u hu
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
    unfold phiAzimuthal
    have h2pi : 2 * Real.pi ≠ 0 := by positivity
    rw [← mul_assoc, mul_one_div_cancel h2pi, one_mul]
    refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    rw [lemma_6_1_part_b α hα u hu φ]
    congr 1; ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  push_cast; field_simp [hpi]; ring

/-- Exact closed-form integral of `max(-A_s(u), 0)` for `s ∈ [0, 0.46]`:
`(3/2) ∫_{-1}^1 max(-A_s(u), 0) du = (2/5) (D_s)^{3/2}` where `D_s = (4 - √10)/3 - s²/2`. -/
lemma spin1_T1_exact (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 0.46) :
    (3 / 2 : ℝ) * ∫ u in (-1 : ℝ)..1, max (-spin1A s u) 0 =
      (2 / 5 : ℝ) * ((4 - Real.sqrt 10) / 3 - s ^ 2 / 2) ^ ((3 : ℝ) / 2) := by
  obtain ⟨h10_lo, h10_hi⟩ := sqrt10_bounds
  obtain ⟨h2_lo, h2_hi⟩ := sqrt2_bounds
  set D : ℝ := (4 - Real.sqrt 10) / 3 - s ^ 2 / 2
  have hD_pos : 0 < D := by dsimp [D]; nlinarith
  set d : ℝ := Real.sqrt D
  have hd_pos : 0 < d := Real.sqrt_pos.mpr hD_pos
  have hd_sq : d ^ 2 = D := Real.sq_sqrt hD_pos.le
  set c : ℝ := Real.sqrt (1 - s ^ 2)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by nlinarith)
  have hc_sq : c ^ 2 = 1 - s ^ 2 := Real.sq_sqrt (by nlinarith)
  have ha0_pos : 0 < spin1_a0 := by unfold spin1_a0; positivity
  -- Roots `um < up` of `spin1A s u = a0 (u - um)(u - up)`, both inside `[-1, 1]`.
  set um : ℝ := (-spin1_b0 * c - d) / (2 * spin1_a0)
  set up : ℝ := (-spin1_b0 * c + d) / (2 * spin1_a0)
  have hdisc : (spin1_b0 * c) ^ 2 - 4 * spin1_a0 * spin1_c0 = D := by
    unfold spin1_a0 spin1_b0 spin1_c0
    have hsq10 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    dsimp [D]
    rw [mul_pow, div_pow, one_pow, hsq2, hc_sq]
    ring_nf; rw [hsq10]; ring
  have hfac : ∀ u : ℝ, spin1A s u = spin1_a0 * (u - um) * (u - up) := fun u ↦ by
    unfold spin1A
    change spin1_a0 * u ^ 2 + spin1_b0 * c * u + spin1_c0 = spin1_a0 * (u - um) * (u - up)
    dsimp [um, up]
    have hne : 2 * spin1_a0 ≠ 0 := by positivity
    field_simp [hne]
    ring_nf; rw [hd_sq, ← hdisc]; ring
  have hum_lt_up : um < up := by
    dsimp [um, up]; rw [div_lt_div_iff_of_pos_right (by positivity)]; linarith
  have hum_ge : -1 ≤ um := by
    dsimp [um]; rw [le_div_iff₀ (by positivity)]
    have hc_le1 : c ≤ 1 := by
      have : c ^ 2 ≤ 1 ^ 2 := by rw [hc_sq]; nlinarith
      nlinarith [hc_pos]
    have hd_lt : d < 0.53 := by
      have : d ^ 2 < 0.53 ^ 2 := by rw [hd_sq]; dsimp [D]; nlinarith
      nlinarith [hd_pos]
    have hb0_lt : spin1_b0 < 0.71 := by
      unfold spin1_b0; rw [div_lt_iff₀ (by positivity)]; nlinarith
    have ha0_gt : 0.79 < spin1_a0 := by unfold spin1_a0; linarith
    nlinarith
  have hup_le : up ≤ 1 := by
    dsimp [up]; rw [div_le_iff₀ (by positivity)]
    have hd_lt : d < 0.53 := by
      have : d ^ 2 < 0.53 ^ 2 := by rw [hd_sq]; dsimp [D]; nlinarith
      nlinarith [hd_pos]
    have hb0_pos : 0 < spin1_b0 := by unfold spin1_b0; positivity
    have ha0_gt : 0.79 < spin1_a0 := by unfold spin1_a0; linarith
    nlinarith
  have hcont : Continuous (fun u : ℝ ↦ max (-spin1A s u) 0) :=
    ((continuous_const.mul (continuous_id.pow 2)).add
      (continuous_const.mul continuous_id) |>.add continuous_const).neg.max continuous_const
  -- Split `∫_{-1}^1 = ∫_{-1}^{um} + ∫_{um}^{up} + ∫_{up}^1`.
  have hsp1 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) (-1) um) (hcont.intervalIntegrable (μ := MeasureTheory.volume) um 1)
  have hsp2 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) um up) (hcont.intervalIntegrable (μ := MeasureTheory.volume) up 1)
  have hleft0 : ∫ u in (-1 : ℝ)..um, max (-spin1A s u) 0 = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun u hu ↦ ?_]
    · simp
    · rw [Set.uIcc_of_le hum_ge] at hu
      have hge0 : 0 ≤ spin1A s u := by rw [hfac u]; exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos ha0_pos.le (by linarith [hu.2])) (by linarith [hu.2, hum_lt_up])
      exact max_eq_right (by linarith)
  have hright0 : ∫ u in up..(1 : ℝ), max (-spin1A s u) 0 = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun u hu ↦ ?_]
    · simp
    · rw [Set.uIcc_of_le hup_le] at hu
      have hge0 : 0 ≤ spin1A s u := by rw [hfac u]; exact mul_nonneg (mul_nonneg ha0_pos.le (by linarith [hu.1, hum_lt_up])) (by linarith [hu.1])
      exact max_eq_right (by linarith)
  have hmid : ∫ u in um..up, max (-spin1A s u) 0 = (spin1_a0 / 6) * (up - um) ^ 3 := by
    rw [intervalIntegral.integral_congr (g := fun u ↦ -spin1A s u) fun u hu ↦ ?_]
    · rw [intervalIntegral.integral_congr (g := fun u ↦ -spin1_a0 * (u - um) * (u - up)) fun u _ ↦ by rw [hfac u]; ring]
      let F : ℝ → ℝ := fun u ↦ -spin1_a0 * ((u - um) ^ 3 / 3 - (up - um) * (u - um) ^ 2 / 2)
      have hcont_g : Continuous (fun u : ℝ ↦ -spin1_a0 * (u - um) * (u - up)) :=
        (continuous_const.mul (continuous_id.sub continuous_const)).mul (continuous_id.sub continuous_const)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := F) (f' := fun u ↦ -spin1_a0 * (u - um) * (u - up)) (a := um) (b := up)
        (fun u _ ↦ by
          have h1 := (((hasDerivAt_id' u).sub_const um).pow 3).div_const 3
          have h2 := ((((hasDerivAt_id' u).sub_const um).pow 2).const_mul (up - um)).div_const 2
          have h3 := (h1.sub h2).const_mul (-spin1_a0)
          convert h3 using 1; ring)
        (hcont_g.intervalIntegrable (μ := MeasureTheory.volume) um up)
      rw [hftc]; dsimp [F]; ring
    · rw [Set.uIcc_of_le hum_lt_up.le] at hu
      have hle0 : spin1A s u ≤ 0 := by rw [hfac u]; exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha0_pos.le (by linarith [hu.1])) (by linarith [hu.2])
      exact max_eq_left (by linarith)
  rw [← hsp1, ← hsp2, hleft0, hright0, zero_add, add_zero, hmid]
  have hdiff : up - um = d / spin1_a0 := by dsimp [um, up]; ring
  rw [hdiff]
  have hrpow : D ^ ((3 : ℝ) / 2) = D * d := by
    rw [show ((3 : ℝ) / 2) = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add hD_pos,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [hrpow]
  have ha0_sq : spin1_a0 ^ 2 = 5 / 8 := by
    unfold spin1_a0; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have ha0_ne : spin1_a0 ≠ 0 := ha0_pos.ne'
  field_simp [ha0_ne]
  rw [hd_sq, ha0_sq]; ring

/-! ### 2. Regime 1 (`s ∈ (0, 0.46]`): Strict Positivity of `N(s) - N(0)` -/

private lemma quad_abs_interval_integral (a b u0 r : ℝ) (hb : b ≠ 0) (hr : 0 ≤ r) :
    ∫ u in (u0 - r)..(u0 + r), (a - b * |u - u0|) ^ 2 =
      (2 / (3 * b)) * (a ^ 3 - (a - b * r) ^ 3) := by
  have hc1 : Continuous (fun u : ℝ ↦ (a - b * |u - u0|) ^ 2) :=
    (continuous_const.sub (continuous_const.mul (continuous_id.sub continuous_const).abs)).pow 2
  have hmid_sp := intervalIntegral.integral_add_adjacent_intervals
    (hc1.intervalIntegrable (μ := MeasureTheory.volume) (u0 - r) u0)
    (hc1.intervalIntegrable (μ := MeasureTheory.volume) u0 (u0 + r))
  rw [← hmid_sp]
  have hL : ∫ u in (u0 - r)..u0, (a - b * |u - u0|) ^ 2 =
      (1 / (3 * b)) * (a ^ 3 - (a - b * r) ^ 3) := by
    rw [intervalIntegral.integral_congr (g := fun u ↦ (a + b * (u - u0)) ^ 2) fun u hu ↦ ?_]
    · let F : ℝ → ℝ := fun u ↦ (a + b * (u - u0)) ^ 3 / (3 * b)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F)
        (f' := fun u ↦ (a + b * (u - u0)) ^ 2) (a := u0 - r) (b := u0)
        (fun u _ ↦ by
          have h1 := ((((hasDerivAt_id' u).sub_const u0).const_mul b).const_add a).pow 3
          have h2 := h1.div_const (3 * b)
          convert h2 using 1
          field_simp [hb]; ring)
        (((continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).pow 2).intervalIntegrable (μ := MeasureTheory.volume) _ _)
      rw [hftc]; dsimp [F]; ring
    · rw [Set.uIcc_of_le (by linarith)] at hu
      rw [abs_of_nonpos (by linarith [hu.2])]; ring
  have hR : ∫ u in u0..(u0 + r), (a - b * |u - u0|) ^ 2 =
      (1 / (3 * b)) * (a ^ 3 - (a - b * r) ^ 3) := by
    rw [intervalIntegral.integral_congr (g := fun u ↦ (a - b * (u - u0)) ^ 2) fun u hu ↦ ?_]
    · let F : ℝ → ℝ := fun u ↦ -((a - b * (u - u0)) ^ 3) / (3 * b)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F)
        (f' := fun u ↦ (a - b * (u - u0)) ^ 2) (a := u0) (b := u0 + r)
        (fun u _ ↦ by
          have h1 := (((((hasDerivAt_id' u).sub_const u0).const_mul b).const_sub a).pow 3).neg
          have h2 := h1.div_const (3 * b)
          convert h2 using 1
          field_simp [hb]; ring)
        (((continuous_const.sub (continuous_const.mul (continuous_id.sub continuous_const))).pow 2).intervalIntegrable (μ := MeasureTheory.volume) _ _)
      rw [hftc]; dsimp [F]; ring
    · rw [Set.uIcc_of_le (by linarith)] at hu
      rw [abs_of_nonneg (by linarith [hu.1])]
  rw [hL, hR]; ring

set_option maxHeartbeats 2000000 in
lemma spin1_regime1_strict (α : ℝ) (hα : α ∈ Set.Icc 0 (Real.pi / 4))
    (hs_pos : 0 < Real.sin (2 * α)) (hs_le : Real.sin (2 * α) ≤ 0.46) :
    spin1MinNegativity < wignerNegativity canonicalSpin1Kernel (psiAlpha α) := by
  set s : ℝ := Real.sin (2 * α)
  obtain ⟨h10_lo, h10_hi⟩ := sqrt10_bounds
  obtain ⟨h2_lo, h2_hi⟩ := sqrt2_bounds
  have hpi_lt := pi_lt_31416
  rw [spin1_negativity_eq_phi_integral α hα]
  -- Decompose `Φ(A_s(u), B_s(u)) = max(-A_s(u), 0) + Φ(|A_s(u)|, B_s(u))` via Lemma 6.2(i).
  have hB_nonneg : ∀ u ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ spin1B s u := fun u hu ↦ by
    unfold spin1B spin1_a0
    have : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    positivity
  have hsplit : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
      phiAzimuthal (spin1A s u) (spin1B s u) =
        max (-spin1A s u) 0 + phiAzimuthal |spin1A s u| (spin1B s u) := by
    intro u hu
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
    exact lemma_6_2_azimuthal_functional.1 (spin1A s u) (spin1B s u) (hB_nonneg u hu)
  have hA_cont : Continuous (spin1A s) :=
    ((continuous_const.mul (continuous_id.pow 2)).add (continuous_const.mul continuous_id)).add continuous_const
  have hB_cont : Continuous (spin1B s) :=
    continuous_const.mul (continuous_const.sub (continuous_id.pow 2))
  have hphi_cont : Continuous (fun u : ℝ ↦ phiAzimuthal |spin1A s u| (spin1B s u)) := by
    unfold phiAzimuthal
    refine continuous_const.mul (continuous_intervalIntegral_of_continuous (by positivity : (0 : ℝ) ≤ 2 * Real.pi) ?_)
    exact (((hA_cont.abs.comp continuous_fst).neg).sub
      ((hB_cont.comp continuous_fst).mul (Real.continuous_cos.comp (continuous_const.mul continuous_snd)))).max
      continuous_const
  have hT1_cont : Continuous (fun u : ℝ ↦ max (-spin1A s u) 0) := hA_cont.neg.max continuous_const
  rw [intervalIntegral.integral_congr hsplit,
    intervalIntegral.integral_add (hT1_cont.intervalIntegrable (μ := MeasureTheory.volume) (-1) 1) (hphi_cont.intervalIntegrable (μ := MeasureTheory.volume) (-1) 1),
    mul_add, spin1_T1_exact s hs_pos.le hs_le]
  -- Lower bound `T1(s) - spin1MinNegativity ≥ -0.15855 * s²` by convexity of `t ↦ t^{3/2}`.
  set D0 : ℝ := (4 - Real.sqrt 10) / 3
  set Ds : ℝ := D0 - s ^ 2 / 2
  have hD0_pos : 0 < D0 := by dsimp [D0]; linarith
  have hDs_pos : 0 < Ds := by dsimp [Ds, D0]; nlinarith
  have hT1_diff : -(0.15855 : ℝ) * s ^ 2 ≤ (2 / 5 : ℝ) * Ds ^ ((3 : ℝ) / 2) - spin1MinNegativity := by
    unfold spin1MinNegativity
    have hr1 : Ds ^ ((3 : ℝ) / 2) = Ds * Real.sqrt Ds := by
      rw [show ((3 : ℝ) / 2) = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add hDs_pos,
        Real.rpow_one, ← Real.sqrt_eq_rpow]
    have hr0 : D0 ^ ((3 : ℝ) / 2) = D0 * Real.sqrt D0 := by
      rw [show ((3 : ℝ) / 2) = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add hD0_pos,
        Real.rpow_one, ← Real.sqrt_eq_rpow]
    rw [hr1, hr0]
    have hconv : (3 / 2 : ℝ) * Real.sqrt D0 * (Ds - D0) ≤ Ds * Real.sqrt Ds - D0 * Real.sqrt D0 := by
      have hsq1 : Real.sqrt Ds ^ 2 = Ds := Real.sq_sqrt hDs_pos.le
      have hsq0 : Real.sqrt D0 ^ 2 = D0 := Real.sq_sqrt hD0_pos.le
      have hident : Ds * Real.sqrt Ds - D0 * Real.sqrt D0 - (3 / 2 : ℝ) * Real.sqrt D0 * (Ds - D0) =
          (Real.sqrt Ds - Real.sqrt D0) ^ 2 * (Real.sqrt Ds + Real.sqrt D0 / 2) := by
        set a := Real.sqrt Ds
        set b := Real.sqrt D0
        have h1 : Ds = a ^ 2 := hsq1.symm
        have h0 : D0 = b ^ 2 := hsq0.symm
        rw [h1, h0]; ring
      have hnn : 0 ≤ (Real.sqrt Ds - Real.sqrt D0) ^ 2 * (Real.sqrt Ds + Real.sqrt D0 / 2) :=
        mul_nonneg (sq_nonneg _) (by positivity)
      linarith
    have hsqrtD0_lt : Real.sqrt D0 < 0.5285 := by
      have : Real.sqrt D0 ^ 2 < 0.5285 ^ 2 := by rw [Real.sq_sqrt hD0_pos.le]; dsimp [D0]; linarith
      nlinarith [Real.sqrt_nonneg D0]
    have hDs_sub : Ds - D0 = -(s ^ 2 / 2) := by dsimp [Ds]; ring
    rw [hDs_sub] at hconv
    nlinarith [sq_nonneg s]
  -- Lower bound `T2(s) = (3/2) ∫_{-1}^1 Φ(|A_s(u)|, B_s(u)) du > 0.16 * s²` on `[up - 0.52 s, up + 0.52 s]`.
  set c : ℝ := Real.sqrt (1 - s ^ 2)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by nlinarith)
  have hc_sq : c ^ 2 = 1 - s ^ 2 := Real.sq_sqrt (by nlinarith)
  have hdisc : (spin1_b0 * c) ^ 2 - 4 * spin1_a0 * spin1_c0 = Ds := by
    unfold spin1_a0 spin1_b0 spin1_c0
    have hsq10 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    dsimp [Ds, D0]
    rw [mul_pow, div_pow, one_pow, hsq2, hc_sq]
    ring_nf; rw [hsq10]; ring
  set up : ℝ := (-spin1_b0 * c + Real.sqrt Ds) / (2 * spin1_a0)
  have hup_root : spin1A s up = 0 := by
    unfold spin1A
    change spin1_a0 * up ^ 2 + spin1_b0 * c * up + spin1_c0 = 0
    dsimp [up]
    have hne : spin1_a0 ≠ 0 := by unfold spin1_a0; positivity
    field_simp [hne]
    linear_combination Real.sq_sqrt hDs_pos.le - hdisc
  have hup_bounds : -0.14 < up ∧ up < -0.11 := by
    have hc_lo : 0.887 < c := by
      have : 0.887 ^ 2 < c ^ 2 := by rw [hc_sq]; nlinarith
      nlinarith [hc_pos]
    have hc_hi : c ≤ 1 := by
      have : c ^ 2 ≤ 1 ^ 2 := by rw [hc_sq]; nlinarith
      nlinarith [hc_pos]
    have hds_lo : 0.416 < Real.sqrt Ds := by
      have : 0.416 ^ 2 < Real.sqrt Ds ^ 2 := by rw [Real.sq_sqrt hDs_pos.le]; dsimp [Ds, D0]; nlinarith
      nlinarith [Real.sqrt_nonneg Ds]
    have hds_hi : Real.sqrt Ds < 0.5285 := by
      have : Real.sqrt Ds ^ 2 < 0.5285 ^ 2 := by rw [Real.sq_sqrt hDs_pos.le]; dsimp [Ds, D0]; nlinarith
      nlinarith [Real.sqrt_nonneg Ds]
    have ha0_lo : 0.7905 < spin1_a0 := by unfold spin1_a0; linarith
    have ha0_hi : spin1_a0 < 0.7906 := by unfold spin1_a0; linarith
    have hb0_lo : 0.7070 < spin1_b0 := by unfold spin1_b0; rw [lt_div_iff₀ (by positivity)]; linarith
    have hb0_hi : spin1_b0 < 0.7072 := by unfold spin1_b0; rw [div_lt_iff₀ (by positivity)]; linarith
    have hc0_lo : 0.0698 < spin1_c0 := by unfold spin1_c0; linarith
    have hc0_hi : spin1_c0 < 0.0699 := by unfold spin1_c0; linarith
    have hbc_lo : 0.627 < spin1_b0 * c := by nlinarith
    have hbc_hi : spin1_b0 * c < 0.7072 := by nlinarith
    have hrat : (spin1_b0 * c - Real.sqrt Ds) * (spin1_b0 * c + Real.sqrt Ds) =
        4 * spin1_a0 * spin1_c0 := by
      have hsqD : Real.sqrt Ds ^ 2 = Ds := Real.sq_sqrt hDs_pos.le
      linear_combination hdisc - hsqD
    have hsum_lo : 1.043 < spin1_b0 * c + Real.sqrt Ds := by linarith
    have hsum_hi : spin1_b0 * c + Real.sqrt Ds < 1.2357 := by linarith
    have hprod_lo : 0.2207 < 4 * spin1_a0 * spin1_c0 := by nlinarith
    have hprod_hi : 4 * spin1_a0 * spin1_c0 < 0.2211 := by nlinarith
    have hdiff_lo : 0.178 < spin1_b0 * c - Real.sqrt Ds := by nlinarith
    have hdiff_hi : spin1_b0 * c - Real.sqrt Ds < 0.212 := by nlinarith
    dsimp [up]
    constructor
    · rw [lt_div_iff₀ (by positivity)]; nlinarith
    · rw [div_lt_iff₀ (by positivity)]; nlinarith
  set r : ℝ := 0.52 * s
  have hr_pos : 0 < r := by positivity
  have hr_le : r ≤ 0.24 := by dsimp [r]; linarith
  have hw_sub : -1 ≤ up - r ∧ up + r ≤ 1 := ⟨by linarith, by linarith⟩
  -- On `[up - r, up + r]`, `B_s(u) ≥ 0.676 * s` and `|A_s(u)| ≤ 0.719 * |u - up|`.
  set Bmin : ℝ := 0.676
  set M2 : ℝ := 0.719
  have hphi_nonneg : ∀ u : ℝ, 0 ≤ phiAzimuthal |spin1A s u| (spin1B s u) := fun u ↦ by
    unfold phiAzimuthal
    refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by positivity) fun _ _ ↦ le_max_right _ _)
  have hwin_lb : ∀ u ∈ Set.Icc (up - r) (up + r),
      (Bmin * s - M2 * |u - up|) ^ 2 / (Real.pi * (Bmin * s)) ≤ phiAzimuthal |spin1A s u| (spin1B s u) := by
    intro u hu
    have hu_abs : |u| ≤ 0.38 := abs_le.mpr ⟨by linarith [hu.1, hup_bounds.1, hr_le],
      by linarith [hu.2, hup_bounds.2, hr_le]⟩
    have h1u : 0.8556 ≤ 1 - u ^ 2 := by
      have hsq : u ^ 2 ≤ 0.38 ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg u) hu_abs 2
      linarith
    have hB_ge : Bmin * s ≤ spin1B s u := by
      unfold spin1B
      have ha0_lo : 0.7905 < spin1_a0 := by unfold spin1_a0; linarith
      have hprod : Bmin ≤ spin1_a0 * (1 - u ^ 2) := by
        dsimp [Bmin]; nlinarith
      have := mul_le_mul_of_nonneg_right hprod hs_pos.le
      linarith
    have hA_le : |spin1A s u| ≤ M2 * |u - up| := by
      have hA_fac : spin1A s u = (u - up) * (Real.sqrt Ds + spin1_a0 * (u - up)) := by
        have hsub : spin1A s u - spin1A s up = (u - up) * (spin1_a0 * (u + up) + spin1_b0 * c) := by
          unfold spin1A; ring
        rw [hup_root, sub_zero] at hsub
        rw [hsub]; congr 1
        dsimp [up]; have hne : spin1_a0 ≠ 0 := by unfold spin1_a0; positivity
        field_simp [hne]; ring
      rw [hA_fac, abs_mul]
      have hds_hi : Real.sqrt Ds < 0.5285 := by
        have : Real.sqrt Ds ^ 2 < 0.5285 ^ 2 := by rw [Real.sq_sqrt hDs_pos.le]; dsimp [Ds, D0]; nlinarith
        nlinarith [Real.sqrt_nonneg Ds]
      have ha0_hi : spin1_a0 < 0.7906 := by unfold spin1_a0; linarith
      have ht_le : |u - up| ≤ 0.24 := abs_le.mpr ⟨by linarith [hu.1, hr_le], by linarith [hu.2, hr_le]⟩
      have hlin : |Real.sqrt Ds + spin1_a0 * (u - up)| ≤ M2 := by
        calc |Real.sqrt Ds + spin1_a0 * (u - up)|
            ≤ |Real.sqrt Ds| + |spin1_a0 * (u - up)| := abs_add_le _ _
          _ = Real.sqrt Ds + spin1_a0 * |u - up| := by
              rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_mul, abs_of_pos (by unfold spin1_a0; positivity)]
          _ ≤ 0.5285 + 0.7906 * 0.24 := by nlinarith [abs_nonneg (u - up)]
          _ ≤ M2 := by dsimp [M2]; norm_num
      have := mul_le_mul_of_nonneg_left hlin (abs_nonneg (u - up))
      linarith
    have hx_le_Bmin : |spin1A s u| ≤ Bmin * s := by
      have ht_le : |u - up| ≤ r := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have : M2 * |u - up| ≤ Bmin * s := by dsimp [M2, Bmin, r] at ht_le ⊢; nlinarith
      linarith
    have hB_pos : 0 < spin1B s u := lt_of_lt_of_le (by dsimp [Bmin]; positivity) hB_ge
    have hquad := (lemma_6_2_azimuthal_functional.2.2.2 |spin1A s u| (spin1B s u) hB_pos
      ⟨abs_nonneg _, hx_le_Bmin.trans hB_ge⟩).2
    -- Monotonicity of `B ↦ (B - x)² / B` for `B ≥ Bmin * s ≥ x ≥ 0`, then `x ≤ M2 |u - up|`.
    have hmonoB : (Bmin * s - |spin1A s u|) ^ 2 / (Real.pi * (Bmin * s)) ≤
        (spin1B s u - |spin1A s u|) ^ 2 / (Real.pi * spin1B s u) := by
      have hBmin_pos : 0 < Bmin * s := by dsimp [Bmin]; positivity
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hdiff : (spin1B s u - |spin1A s u|) ^ 2 * (Real.pi * (Bmin * s)) -
          (Bmin * s - |spin1A s u|) ^ 2 * (Real.pi * spin1B s u) =
          Real.pi * (spin1B s u - Bmin * s) * (Bmin * s * spin1B s u - |spin1A s u| ^ 2) := by ring
      have h1 : 0 ≤ spin1B s u - Bmin * s := by linarith
      have h2 : 0 ≤ Bmin * s * spin1B s u - |spin1A s u| ^ 2 := by nlinarith [abs_nonneg (spin1A s u)]
      have : 0 ≤ Real.pi * (spin1B s u - Bmin * s) * (Bmin * s * spin1B s u - |spin1A s u| ^ 2) := by positivity
      linarith
    have hmonoX : (Bmin * s - M2 * |u - up|) ^ 2 / (Real.pi * (Bmin * s)) ≤
        (Bmin * s - |spin1A s u|) ^ 2 / (Real.pi * (Bmin * s)) := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have h0 : 0 ≤ Bmin * s - M2 * |u - up| := by
        have ht_le : |u - up| ≤ r := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
        dsimp [Bmin, M2, r] at ht_le ⊢; nlinarith
      exact pow_le_pow_left₀ h0 (by linarith) 2
    exact (hmonoX.trans hmonoB).trans hquad
  -- Integrate `(Bmin * s - M2 * |u - up|)² / (π Bmin s)` over `[up - r, up + r]`.
  have hT2_lb : (3 / 2 : ℝ) * ∫ u in (-1 : ℝ)..1, phiAzimuthal |spin1A s u| (spin1B s u) ≥ 0.16 * s ^ 2 := by
    have hsp1 := intervalIntegral.integral_add_adjacent_intervals
      (hphi_cont.intervalIntegrable (μ := MeasureTheory.volume) (-1) (up - r)) (hphi_cont.intervalIntegrable (μ := MeasureTheory.volume) (up - r) 1)
    have hsp2 := intervalIntegral.integral_add_adjacent_intervals
      (hphi_cont.intervalIntegrable (μ := MeasureTheory.volume) (up - r) (up + r)) (hphi_cont.intervalIntegrable (μ := MeasureTheory.volume) (up + r) 1)
    have ha : 0 ≤ ∫ u in (-1 : ℝ)..(up - r), phiAzimuthal |spin1A s u| (spin1B s u) :=
      intervalIntegral.integral_nonneg hw_sub.1 fun u _ ↦ hphi_nonneg u
    have hb : 0 ≤ ∫ u in (up + r)..(1 : ℝ), phiAzimuthal |spin1A s u| (spin1B s u) :=
      intervalIntegral.integral_nonneg hw_sub.2 fun u _ ↦ hphi_nonneg u
    have hsub_int : ∫ u in (up - r)..(up + r), (Bmin * s - M2 * |u - up|) ^ 2 / (Real.pi * (Bmin * s)) ≤
        ∫ u in (up - r)..(up + r), phiAzimuthal |spin1A s u| (spin1B s u) :=
      intervalIntegral.integral_mono_on (by linarith)
        (((((continuous_const.sub (continuous_const.mul (continuous_id.sub continuous_const).abs)).pow 2)).div_const _).intervalIntegrable (μ := MeasureTheory.volume) _ _)
        (hphi_cont.intervalIntegrable (μ := MeasureTheory.volume) _ _) hwin_lb
    -- Compute `∫_{up - r}^{up + r} (Bmin s - M2 |u - up|)² du = (2 / (3 M2)) * ((Bmin s)³ - (Bmin s - M2 r)³)`.
    have hquad_int : ∫ u in (up - r)..(up + r), (Bmin * s - M2 * |u - up|) ^ 2 =
        (2 / (3 * M2)) * ((Bmin * s) ^ 3 - (Bmin * s - M2 * r) ^ 3) :=
      quad_abs_interval_integral (Bmin * s) M2 up r (by dsimp [M2]; norm_num) hr_pos.le
    rw [intervalIntegral.integral_div, hquad_int] at hsub_int
    have hnum : (3 / 2 : ℝ) * (((2 / (3 * M2)) * ((Bmin * s) ^ 3 - (Bmin * s - M2 * r) ^ 3)) / (Real.pi * (Bmin * s))) ≥
        0.16 * s ^ 2 := by
      have hfact : (3 / 2 : ℝ) * (((2 / (3 * M2)) * ((Bmin * s) ^ 3 - (Bmin * s - M2 * r) ^ 3)) / (Real.pi * (Bmin * s))) =
          ((Bmin ^ 3 - (Bmin - M2 * 0.52) ^ 3) / (Real.pi * Bmin * M2)) * s ^ 2 := by
        dsimp [r]
        have hM2 : M2 ≠ 0 := by dsimp [M2]; norm_num
        have hB : Bmin ≠ 0 := by dsimp [Bmin]; norm_num
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        have hs_ne : s ≠ 0 := hs_pos.ne'
        field_simp [hM2, hB, hpi, hs_ne]
      rw [hfact, ge_iff_le]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg s)
      rw [le_div_iff₀ (by dsimp [Bmin, M2]; positivity)]
      have hnum_c : (0.16 : ℝ) * (3.1416 * 0.676 * 0.719) ≤
          0.676 ^ 3 - (0.676 - 0.719 * 0.52) ^ 3 := by norm_num
      have hpi_c : (0.16 : ℝ) * (Real.pi * 0.676 * 0.719) ≤
          0.16 * (3.1416 * 0.676 * 0.719) := by linarith [hpi_lt]
      exact hpi_c.trans hnum_c
    linarith [hsp1, hsp2, ha, hb, hsub_int, hnum]
  nlinarith [hT1_diff, hT2_lb, sq_nonneg s, hs_pos]

/-! ### 3. Regime 2 (`s ∈ [0.46, 1]`): Strict Positivity via Convexity Pairing `u ↔ -u` -/

set_option maxHeartbeats 800000 in
lemma spin1_regime2_strict (α : ℝ) (hα : α ∈ Set.Icc 0 (Real.pi / 4))
    (hs_ge : 0.46 ≤ Real.sin (2 * α)) :
    spin1MinNegativity < wignerNegativity canonicalSpin1Kernel (psiAlpha α) := by
  set s : ℝ := Real.sin (2 * α)
  obtain ⟨h10_lo, h10_hi⟩ := sqrt10_bounds
  have hpi_lt := pi_lt_31416
  rw [spin1_negativity_eq_phi_integral α hα]
  have hA_cont : Continuous (spin1A s) :=
    ((continuous_const.mul (continuous_id.pow 2)).add (continuous_const.mul continuous_id)).add continuous_const
  have hB_cont : Continuous (spin1B s) :=
    continuous_const.mul (continuous_const.sub (continuous_id.pow 2))
  have hF_cont : Continuous (fun u : ℝ ↦ phiAzimuthal (spin1A s u) (spin1B s u)) := by
    unfold phiAzimuthal
    refine continuous_const.mul (continuous_intervalIntegral_of_continuous (by positivity : (0 : ℝ) ≤ 2 * Real.pi) ?_)
    exact (((hA_cont.comp continuous_fst).neg).sub
      ((hB_cont.comp continuous_fst).mul (Real.continuous_cos.comp (continuous_const.mul continuous_snd)))).max
      continuous_const
  -- Pair `u` with `-u`: `∫_{-1}^1 F(u) du = (1/2) ∫_{-1}^1 (F(u) + F(-u)) du ≥ ∫_{-1}^1 Φ(a0 u² + c0, B_{0.46}(u)) du`.
  have hsym : ∫ u in (-1 : ℝ)..1, phiAzimuthal (spin1A s u) (spin1B s u) =
      ∫ u in (-1 : ℝ)..1, phiAzimuthal (spin1A s (-u)) (spin1B s (-u)) := by
    have h := intervalIntegral.integral_comp_neg (f := fun u ↦ phiAzimuthal (spin1A s u) (spin1B s u)) (a := (-1 : ℝ)) (b := 1)
    simpa using h.symm
  have hpair_ge : ∀ u ∈ Set.Icc (-1 : ℝ) 1,
      phiAzimuthal (spin1_a0 * u ^ 2 + spin1_c0) (spin1B 0.46 u) ≤
        (phiAzimuthal (spin1A s u) (spin1B s u) + phiAzimuthal (spin1A s (-u)) (spin1B s (-u))) / 2 := by
    intro u hu
    have h1u : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    have hBs_nn : 0 ≤ spin1B s u := by unfold spin1B spin1_a0; positivity
    have hB46_nn : 0 ≤ spin1B 0.46 u := by unfold spin1B spin1_a0; positivity
    have hB_le : spin1B 0.46 u ≤ spin1B s u := by
      unfold spin1B spin1_a0
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs_ge (by positivity)) h1u
    have hB_even : spin1B s (-u) = spin1B s u := by unfold spin1B; ring
    have hmid_A : (1 / 2 : ℝ) * spin1A s u + (1 / 2 : ℝ) * spin1A s (-u) = spin1_a0 * u ^ 2 + spin1_c0 := by
      unfold spin1A; ring
    have hconv := (lemma_6_2_azimuthal_functional.2.1 (spin1B s u) hBs_nn).2
      (Set.mem_univ (spin1A s u)) (Set.mem_univ (spin1A s (-u))) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    simp only [smul_eq_mul, hmid_A] at hconv
    have hmono := lemma_6_2_azimuthal_functional.2.2.1 (spin1_a0 * u ^ 2 + spin1_c0) hB46_nn hBs_nn hB_le
    rw [hB_even]; linarith
  have hG_cont : Continuous (fun u : ℝ ↦ phiAzimuthal (spin1_a0 * u ^ 2 + spin1_c0) (spin1B 0.46 u)) := by
    unfold phiAzimuthal
    refine continuous_const.mul (continuous_intervalIntegral_of_continuous (by positivity : (0 : ℝ) ≤ 2 * Real.pi) ?_)
    have hA0 : Continuous (fun u : ℝ ↦ spin1_a0 * u ^ 2 + spin1_c0) :=
      (continuous_const.mul (continuous_id.pow 2)).add continuous_const
    have hB46 : Continuous (spin1B 0.46) := continuous_const.mul (continuous_const.sub (continuous_id.pow 2))
    exact (((hA0.comp continuous_fst).neg).sub
      ((hB46.comp continuous_fst).mul (Real.continuous_cos.comp (continuous_const.mul continuous_snd)))).max
      continuous_const
  have hstep1 : ∫ u in (-1 : ℝ)..1, phiAzimuthal (spin1_a0 * u ^ 2 + spin1_c0) (spin1B 0.46 u) ≤
      ∫ u in (-1 : ℝ)..1, phiAzimuthal (spin1A s u) (spin1B s u) := by
    have hFn_cont : Continuous (fun u : ℝ ↦ phiAzimuthal (spin1A s (-u)) (spin1B s (-u))) :=
      hF_cont.comp continuous_neg
    have havg_cont : Continuous (fun u : ℝ ↦
        (phiAzimuthal (spin1A s u) (spin1B s u) + phiAzimuthal (spin1A s (-u)) (spin1B s (-u))) / 2) :=
      (hF_cont.add hFn_cont).div_const 2
    have havg : ∫ u in (-1 : ℝ)..1,
        (phiAzimuthal (spin1A s u) (spin1B s u) + phiAzimuthal (spin1A s (-u)) (spin1B s (-u))) / 2 =
        ∫ u in (-1 : ℝ)..1, phiAzimuthal (spin1A s u) (spin1B s u) := by
      rw [intervalIntegral.integral_div,
        intervalIntegral.integral_add
          (hF_cont.intervalIntegrable (μ := MeasureTheory.volume) (-1) 1)
          (hFn_cont.intervalIntegrable (μ := MeasureTheory.volume) (-1) 1), ← hsym]
      ring
    rw [← havg]
    exact intervalIntegral.integral_mono_on (by norm_num)
      (hG_cont.intervalIntegrable (μ := MeasureTheory.volume) (-1) 1)
      (havg_cont.intervalIntegrable (μ := MeasureTheory.volume) (-1) 1) hpair_ge
  -- Lower bound `∫_{-1}^1 G(u) du ≥ ∫_{-uq}^{uq} (α_q - β_q u²)² / (π · 0.46 a0) du`.
  set αq : ℝ := 0.46 * spin1_a0 - spin1_c0
  set βq : ℝ := 1.46 * spin1_a0
  have ha0_lo : 0.7905 < spin1_a0 := by unfold spin1_a0; linarith
  have ha0_hi : spin1_a0 < 0.7906 := by unfold spin1_a0; linarith
  have hc0_lo : 0.0698 < spin1_c0 := by unfold spin1_c0; linarith
  have hc0_hi : spin1_c0 < 0.0699 := by unfold spin1_c0; linarith
  have hαq_pos : 0 < αq := by dsimp [αq]; linarith
  have hβq_pos : 0 < βq := by dsimp [βq]; linarith
  set uq : ℝ := Real.sqrt (αq / βq)
  have huq_pos : 0 < uq := Real.sqrt_pos.mpr (div_pos hαq_pos hβq_pos)
  have huq_sq : uq ^ 2 = αq / βq := Real.sq_sqrt (div_nonneg hαq_pos.le hβq_pos.le)
  have huq_lt1 : uq < 1 := by
    have : uq ^ 2 < 1 ^ 2 := by rw [one_pow, huq_sq, div_lt_one hβq_pos]; dsimp [αq, βq]; linarith
    nlinarith [huq_pos]
  have hG_nonneg : ∀ u : ℝ, 0 ≤ phiAzimuthal (spin1_a0 * u ^ 2 + spin1_c0) (spin1B 0.46 u) := fun u ↦ by
    unfold phiAzimuthal
    exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by positivity) fun _ _ ↦ le_max_right _ _)
  have hsp1 := intervalIntegral.integral_add_adjacent_intervals
    (hG_cont.intervalIntegrable (μ := MeasureTheory.volume) (-1) (-uq)) (hG_cont.intervalIntegrable (μ := MeasureTheory.volume) (-uq) 1)
  have hsp2 := intervalIntegral.integral_add_adjacent_intervals
    (hG_cont.intervalIntegrable (μ := MeasureTheory.volume) (-uq) uq) (hG_cont.intervalIntegrable (μ := MeasureTheory.volume) uq 1)
  have hL_nn : 0 ≤ ∫ u in (-1 : ℝ)..(-uq), phiAzimuthal (spin1_a0 * u ^ 2 + spin1_c0) (spin1B 0.46 u) :=
    intervalIntegral.integral_nonneg (by linarith) fun u _ ↦ hG_nonneg u
  have hR_nn : 0 ≤ ∫ u in uq..(1 : ℝ), phiAzimuthal (spin1_a0 * u ^ 2 + spin1_c0) (spin1B 0.46 u) :=
    intervalIntegral.integral_nonneg huq_lt1.le fun u _ ↦ hG_nonneg u
  have hmid_lb : ∫ u in (-uq)..uq, (αq - βq * u ^ 2) ^ 2 / (Real.pi * (0.46 * spin1_a0)) ≤
      ∫ u in (-uq)..uq, phiAzimuthal (spin1_a0 * u ^ 2 + spin1_c0) (spin1B 0.46 u) := by
    refine intervalIntegral.integral_mono_on (by linarith)
      ((((continuous_const.sub (continuous_const.mul (continuous_id.pow 2))).pow 2).div_const _).intervalIntegrable (μ := MeasureTheory.volume) _ _)
      (hG_cont.intervalIntegrable (μ := MeasureTheory.volume) _ _) fun u hu ↦ ?_
    have hu2_le : u ^ 2 ≤ αq / βq := by
      have : |u| ≤ uq := abs_le.mpr hu
      rw [← sq_abs, ← huq_sq]; exact pow_le_pow_left₀ (abs_nonneg u) this 2
    have hq_nn : 0 ≤ αq - βq * u ^ 2 := by
      have : βq * u ^ 2 ≤ αq := by rwa [le_div_iff₀' hβq_pos] at hu2_le
      linarith
    have hdiff_eq : spin1B 0.46 u - (spin1_a0 * u ^ 2 + spin1_c0) = αq - βq * u ^ 2 := by
      unfold spin1B; dsimp [αq, βq]; ring
    have hx_pos : 0 < spin1_a0 * u ^ 2 + spin1_c0 := by nlinarith [sq_nonneg u, ha0_lo, hc0_lo]
    have hx_nn : 0 ≤ spin1_a0 * u ^ 2 + spin1_c0 := hx_pos.le
    have hB_pos : 0 < spin1B 0.46 u := by linarith
    have hB_le : spin1B 0.46 u ≤ 0.46 * spin1_a0 := by unfold spin1B; nlinarith [sq_nonneg u]
    have hquad := (lemma_6_2_azimuthal_functional.2.2.2 (spin1_a0 * u ^ 2 + spin1_c0) (spin1B 0.46 u)
      hB_pos ⟨hx_nn, by linarith⟩).2
    rw [hdiff_eq] at hquad
    have hden : (αq - βq * u ^ 2) ^ 2 / (Real.pi * (0.46 * spin1_a0)) ≤
        (αq - βq * u ^ 2) ^ 2 / (Real.pi * spin1B 0.46 u) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (mul_le_mul_of_nonneg_left hB_le Real.pi_pos.le)
    exact hden.trans hquad
  have hpoly_int : ∫ u in (-uq)..uq, (αq - βq * u ^ 2) ^ 2 = (16 / 15 : ℝ) * αq ^ 2 * uq := by
    let F : ℝ → ℝ := fun u ↦ αq ^ 2 * u - (2 / 3 : ℝ) * αq * βq * u ^ 3 + (1 / 5 : ℝ) * βq ^ 2 * u ^ 5
    have hcont_p : Continuous (fun u : ℝ ↦ (αq - βq * u ^ 2) ^ 2) :=
      (continuous_const.sub (continuous_const.mul (continuous_id.pow 2))).pow 2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := F) (f' := fun u ↦ (αq - βq * u ^ 2) ^ 2) (a := -uq) (b := uq)
      (fun u _ ↦ by
        have h1 := (hasDerivAt_id' u).const_mul (αq ^ 2)
        have h2 := ((hasDerivAt_id' u).pow 3).const_mul ((2 / 3 : ℝ) * αq * βq)
        have h3 := ((hasDerivAt_id' u).pow 5).const_mul ((1 / 5 : ℝ) * βq ^ 2)
        convert (h1.sub h2).add h3 using 1; ring)
      (hcont_p.intervalIntegrable (μ := MeasureTheory.volume) _ _)
    rw [hftc]; dsimp [F]
    have hβu2 : βq * uq ^ 2 = αq := by rw [huq_sq]; field_simp [hβq_pos.ne']
    linear_combination -(4 / 3 : ℝ) * αq * uq * hβu2 + (2 / 5 : ℝ) * (βq * uq ^ 2 + αq) * uq * hβu2
  rw [intervalIntegral.integral_div, hpoly_int] at hmid_lb
  -- Final rational verification: `(3/2) * ((16/15) αq² uq / (π · 0.46 a0)) > spin1MinNegativity`.
  have hnum_strict : spin1MinNegativity <
      (3 / 2 : ℝ) * (((16 / 15 : ℝ) * αq ^ 2 * uq) / (Real.pi * (0.46 * spin1_a0))) := by
    have hN0_lt : spin1MinNegativity < 0.05904 := by
      unfold spin1MinNegativity
      set D0 : ℝ := (4 - Real.sqrt 10) / 3
      have hD0_pos : 0 < D0 := by dsimp [D0]; linarith
      have hr : D0 ^ ((3 : ℝ) / 2) = D0 * Real.sqrt D0 := by
        rw [show ((3 : ℝ) / 2) = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add hD0_pos,
          Real.rpow_one, ← Real.sqrt_eq_rpow]
      rw [hr]
      have hsq : Real.sqrt D0 < 0.5285 := by
        have : Real.sqrt D0 ^ 2 < 0.5285 ^ 2 := by rw [Real.sq_sqrt hD0_pos.le]; dsimp [D0]; linarith
        nlinarith [Real.sqrt_nonneg D0]
      have hD0_lt : D0 < 0.27927 := by dsimp [D0]; linarith
      nlinarith
    have hαq_gt : 0.2937 < αq := by dsimp [αq]; linarith
    have hβq_lt : βq < 1.1543 := by dsimp [βq]; linarith
    have huq_gt : 0.5044 < uq := by
      have : 0.5044 ^ 2 < uq ^ 2 := by
        rw [huq_sq, lt_div_iff₀ hβq_pos]; nlinarith
      nlinarith [huq_pos]
    have hlb_gt : 0.060 < (3 / 2 : ℝ) * (((16 / 15 : ℝ) * αq ^ 2 * uq) / (Real.pi * (0.46 * spin1_a0))) := by
      rw [show (3 / 2 : ℝ) * (((16 / 15 : ℝ) * αq ^ 2 * uq) / (Real.pi * (0.46 * spin1_a0))) =
        (8 / 5 : ℝ) * αq ^ 2 * uq / (Real.pi * (0.46 * spin1_a0)) by ring]
      rw [lt_div_iff₀ (by positivity)]
      have hnum1 : 0.08625 < αq ^ 2 := by nlinarith
      have hnum2 : 0.04350 < αq ^ 2 * uq := by nlinarith
      have hden1 : Real.pi * (0.46 * spin1_a0) < 1.143 := by nlinarith [Real.pi_pos]
      linarith
    linarith
  linarith

/-! ### 4. Proof of Theorem 1.3 (Spin-1 Coherent-State Minimality) -/

private lemma spinRot_conjTranspose_mul_self (twoJ : ℕ) (a : Vec3) (θ : ℝ) :
    (spinRot twoJ a θ)ᴴ * spinRot twoJ a θ = 1 := by
  rw [← spinRot_neg_eq_conjTranspose, ← spinRot_add, neg_add_cancel, spinRot_zero]

/-- `wignerNegativity canonicalSpin1Kernel` is invariant under `IsSU2EquivSpin1`. -/
lemma wignerNegativity_eq_of_isSU2EquivSpin1 {ψ φ : SpinHilbert 2} (h : IsSU2EquivSpin1 ψ φ) :
    wignerNegativity canonicalSpin1Kernel ψ = wignerNegativity canonicalSpin1Kernel φ := by
  have hcov_rot : ∀ (a : Sphere2) (θ : ℝ) (χ : SpinHilbert 2),
      let χ' : SpinHilbert 2 := WithLp.toLp 2 (fun r ↦ ∑ c, spinRot 2 a.1 θ r c * χ c)
      wignerNegativity canonicalSpin1Kernel χ' = wignerNegativity canonicalSpin1Kernel χ := by
    intro a θ χ χ'
    have hW : ∀ n : Sphere2,
        wignerPureReal canonicalSpin1Kernel χ' n =
        wignerPureReal canonicalSpin1Kernel χ (rodriguesS2 a (-θ) n) := by
      intro n
      unfold wignerPureReal
      congr 1
      have hcov := canonicalSpin1Kernel_isSWKernel.covariant a (-θ) n
      rw [spinRot_neg_eq_conjTranspose, Matrix.conjTranspose_conjTranspose] at hcov
      rw [← hcov]
      unfold expectVal χ'
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum,
        star_sum, star_mul', star_star]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext c; rw [Finset.sum_comm]; arg 2; ext k; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦
        Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    unfold wignerNegativity
    simp_rw [hW]
    have hcont : Continuous (fun n : Sphere2 ↦ max (-wignerPureReal canonicalSpin1Kernel χ n) 0) :=
      (wignerFn_rankOneProj_continuous canonicalSpin1Kernel_isSWKernel χ).neg.max continuous_const
    exact sphereMuIntegral_rodriguesS2 2 a (-θ) hcont
  obtain ⟨U, γ, ⟨a1, a2, a3, θ1, θ2, θ3, rfl⟩, hφ⟩ := h
  let χ1 : SpinHilbert 2 := WithLp.toLp 2 (fun r ↦ ∑ c, spinRot 2 a3.1 θ3 r c * ψ c)
  let χ2 : SpinHilbert 2 := WithLp.toLp 2 (fun r ↦ ∑ c, spinRot 2 a2.1 θ2 r c * χ1 c)
  let χ3 : SpinHilbert 2 := WithLp.toLp 2 (fun r ↦ ∑ c, spinRot 2 a1.1 θ1 r c * χ2 c)
  have hχ3_eq : ∀ r : Fin 3, Complex.exp (Complex.I * (γ : ℂ)) * χ3 r = φ r := by
    intro r; rw [← hφ r]; congr 1
    have hmul1 : χ1.ofLp = spinRot 2 a3.1 θ3 *ᵥ ψ.ofLp := by ext i; simp [χ1, Matrix.mulVec, dotProduct]
    have hmul2 : χ2.ofLp = spinRot 2 a2.1 θ2 *ᵥ χ1.ofLp := by ext i; simp [χ2, Matrix.mulVec, dotProduct]
    have hmul3 : χ3.ofLp = spinRot 2 a1.1 θ1 *ᵥ χ2.ofLp := by ext i; simp [χ3, Matrix.mulVec, dotProduct]
    have htot : χ3.ofLp = (spinRot 2 a1.1 θ1 * spinRot 2 a2.1 θ2 * spinRot 2 a3.1 θ3) *ᵥ ψ.ofLp := by
      rw [hmul3, hmul2, hmul1, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    simpa [Matrix.mulVec, dotProduct] using congr_fun htot r
  have hphase : wignerNegativity canonicalSpin1Kernel φ = wignerNegativity canonicalSpin1Kernel χ3 := by
    unfold wignerNegativity; congr 1; funext n; congr 2; unfold wignerPureReal; congr 1
    unfold expectVal
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← hχ3_eq r, ← hχ3_eq c, star_mul']
    have hunit : star (Complex.exp (Complex.I * (γ : ℂ))) * Complex.exp (Complex.I * (γ : ℂ)) = 1 := by
      rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
      have : -Complex.I * (γ : ℂ) + Complex.I * (γ : ℂ) = 0 := by ring
      rw [this, Complex.exp_zero]
    calc star (Complex.exp (Complex.I * (γ : ℂ))) * star (χ3 r) * canonicalSpin1Kernel n r c *
            (Complex.exp (Complex.I * (γ : ℂ)) * χ3 c)
        = (star (Complex.exp (Complex.I * (γ : ℂ))) * Complex.exp (Complex.I * (γ : ℂ))) *
            (star (χ3 r) * canonicalSpin1Kernel n r c * χ3 c) := by ring
      _ = star (χ3 r) * canonicalSpin1Kernel n r c * χ3 c := by rw [hunit, one_mul]
  rw [hphase, hcov_rot a1 θ1 χ2, hcov_rot a2 θ2 χ1, hcov_rot a3 θ3 ψ]

/-- **Theorem 1.3 (Spin-1 Coherent-State Minimality)** (Section 1, Eq. 1.4; Section 6.2, p. 22). -/
theorem theorem_1_3_spin1_coherent_minimality
    (ψ : SpinHilbert 2) (hψ : ‖ψ‖ = 1) :
    wignerNegativity canonicalSpin1Kernel ψ ≥ spin1MinNegativity ∧
    (wignerNegativity canonicalSpin1Kernel ψ = spin1MinNegativity ↔ IsSpin1Coherent ψ) := by
  obtain ⟨α, ⟨hα_mem, hequiv⟩, hα_uniq⟩ := lemma_6_1_spin1_normal_form.1 ψ hψ
  have hneg_eq : wignerNegativity canonicalSpin1Kernel ψ =
      wignerNegativity canonicalSpin1Kernel (psiAlpha α) :=
    wignerNegativity_eq_of_isSU2EquivSpin1 hequiv
  have hneg_zero : wignerNegativity canonicalSpin1Kernel (psiAlpha 0) = spin1MinNegativity := by
    rw [spin1_negativity_eq_phi_integral 0 ⟨le_rfl, by positivity⟩]
    simp only [mul_zero, Real.sin_zero]
    have hphi0 : ∀ u : ℝ, phiAzimuthal (spin1A 0 u) (spin1B 0 u) = max (-spin1A 0 u) 0 := fun u ↦ by
      unfold spin1B phiAzimuthal
      simp only [mul_zero, zero_mul, sub_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      have h2pi : 2 * Real.pi ≠ 0 := by positivity
      field_simp [h2pi]
    simp_rw [hphi0]
    rw [spin1_T1_exact 0 le_rfl (by norm_num)]
    unfold spin1MinNegativity; norm_num
  have hstrict_of_pos : 0 < α → spin1MinNegativity < wignerNegativity canonicalSpin1Kernel (psiAlpha α) := by
    intro hα_pos
    have hs_pos : 0 < Real.sin (2 * α) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hα_mem.2, Real.pi_pos])
    by_cases hs : Real.sin (2 * α) ≤ 0.46
    · exact spin1_regime1_strict α hα_mem hs_pos hs
    · push Not at hs
      exact spin1_regime2_strict α hα_mem hs.le
  -- Equivalence: `α = 0 ↔ IsSpin1Coherent ψ`.
  have hcoh_iff : α = 0 ↔ IsSpin1Coherent ψ := by
    constructor
    · rintro rfl
      refine ⟨hψ, ?_⟩
      obtain ⟨U, γ, ⟨a1, a2, a3, θ1, θ2, θ3, rfl⟩, hφ⟩ := hequiv
      let n : Sphere2 := rodriguesS2 a3 (-θ3) (rodriguesS2 a2 (-θ2) (rodriguesS2 a1 (-θ1) ezS2))
      refine ⟨n, fun r ↦ ?_⟩
      have hdot_eq : spinDotJ 2 n.1 =
          (spinRot 2 a1.1 θ1 * spinRot 2 a2.1 θ2 * spinRot 2 a3.1 θ3)ᴴ *
          spinJz 2 * (spinRot 2 a1.1 θ1 * spinRot 2 a2.1 θ2 * spinRot 2 a3.1 θ3) := by
        have h1 : spinDotJ 2 ezS2.1 = spinJz 2 := by unfold spinDotJ; simp [ezS2, mkVec3]
        have hstep := fun (a : Sphere2) (θ : ℝ) (v : Vec3) ↦ by
          have h := spinRot_conj_spinDotJ 2 a (-θ) v
          rw [spinRot_neg_eq_conjTranspose, Matrix.conjTranspose_conjTranspose] at h
          exact h.symm
        change spinDotJ 2 (rodriguesVec a3 (-θ3) (rodriguesVec a2 (-θ2) (rodriguesVec a1 (-θ1) ezS2.1))) = _
        rw [hstep a3 θ3, hstep a2 θ2, hstep a1 θ1, h1]
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      have hU_unit : (spinRot 2 a1.1 θ1 * spinRot 2 a2.1 θ2 * spinRot 2 a3.1 θ3)ᴴ *
          (spinRot 2 a1.1 θ1 * spinRot 2 a2.1 θ2 * spinRot 2 a3.1 θ3) = 1 := by
        have u1 := spinRot_conjTranspose_mul_self 2 a1.1 θ1
        have u2 := spinRot_conjTranspose_mul_self 2 a2.1 θ2
        have u3 := spinRot_conjTranspose_mul_self 2 a3.1 θ3
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        calc (spinRot 2 a3.1 θ3)ᴴ * ((spinRot 2 a2.1 θ2)ᴴ * ((spinRot 2 a1.1 θ1)ᴴ *
              (spinRot 2 a1.1 θ1 * (spinRot 2 a2.1 θ2 * spinRot 2 a3.1 θ3))))
            = (spinRot 2 a3.1 θ3)ᴴ * ((spinRot 2 a2.1 θ2)ᴴ * (((spinRot 2 a1.1 θ1)ᴴ *
              spinRot 2 a1.1 θ1) * (spinRot 2 a2.1 θ2 * spinRot 2 a3.1 θ3))) := by simp [Matrix.mul_assoc]
          _ = (spinRot 2 a3.1 θ3)ᴴ * (((spinRot 2 a2.1 θ2)ᴴ * spinRot 2 a2.1 θ2) * spinRot 2 a3.1 θ3) := by
              rw [u1, Matrix.one_mul, Matrix.mul_assoc]
          _ = 1 := by rw [u2, Matrix.one_mul, u3]
      have hJz_psi0 : spinJz 2 *ᵥ (psiAlpha 0).ofLp = (psiAlpha 0).ofLp := by
        ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, spinJz, spinM, psiAlpha, dickeBasis] <;> norm_num
      let U0 := spinRot 2 a1.1 θ1 * spinRot 2 a2.1 θ2 * spinRot 2 a3.1 θ3
      have hUψ : U0 *ᵥ ψ.ofLp = Complex.exp (-(Complex.I * (γ : ℂ))) • (psiAlpha 0).ofLp := by
        ext i
        have hi := hφ i
        have hmul := congr_arg (Complex.exp (-(Complex.I * (γ : ℂ))) * ·) hi
        rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul] at hmul
        simpa [U0, Matrix.mulVec, dotProduct] using hmul
      have hdot_mul : spinDotJ 2 n.1 *ᵥ ψ.ofLp = ψ.ofLp := by
        rw [hdot_eq, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          hUψ, Matrix.mulVec_smul, hJz_psi0, ← hUψ, Matrix.mulVec_mulVec, hU_unit, Matrix.one_mulVec]
      simpa [Matrix.mulVec, dotProduct] using congr_fun hdot_mul r
    · rintro ⟨_, n, hn⟩
      obtain ⟨b, θ, hbθ⟩ := exists_rodrigues_ez_eq n
      let φ : SpinHilbert 2 := WithLp.toLp 2 (fun r ↦ ∑ c, (spinRot 2 b.1 (-θ)) r c * ψ c)
      -- `spinJz 2 *ᵥ φ = φ`, so `φ 0 = 0`, `φ 1 = 0`, `‖φ 2‖ = 1`, hence `IsSU2EquivSpin1 ψ (psiAlpha 0)`.
      have hJz_φ : spinJz 2 *ᵥ φ.ofLp = φ.ofLp := by
        have hcov : spinRot 2 b.1 (-θ) * spinDotJ 2 n.1 * (spinRot 2 b.1 (-θ))ᴴ = spinJz 2 := by
          rw [spinRot_conj_spinDotJ]
          have hn_eq : rodriguesVec b (-θ) n.1 = ezS2.1 := by
            have h1 : rodriguesVec b θ ezS2.1 = n.1 := hbθ
            rw [← h1, rodriguesVec_add, neg_add_cancel, rodriguesVec_zero]
          rw [hn_eq]; unfold spinDotJ; simp [ezS2, mkVec3]
        have hψ_eig : spinDotJ 2 n.1 *ᵥ ψ.ofLp = ψ.ofLp := by
          ext r; simpa [Matrix.mulVec, dotProduct] using hn r
        have hφ_eq : φ.ofLp = spinRot 2 b.1 (-θ) *ᵥ ψ.ofLp := by ext r; simp [φ, Matrix.mulVec, dotProduct]
        rw [hφ_eq, ← hcov, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
          spinRot_conjTranspose_mul_self 2 b.1 (-θ), Matrix.mul_one, ← Matrix.mulVec_mulVec, hψ_eig]
      have hφ0 : φ 0 = 0 := by
        have := congr_fun hJz_φ 0
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, spinJz, spinM, Matrix.diagonal_apply] at this
        norm_num at this
        linear_combination -this / 2
      have hφ1 : φ 1 = 0 := by
        have := congr_fun hJz_φ 1
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, spinJz, spinM, Matrix.diagonal_apply] at this
        norm_num at this
        exact this.symm
      have hφ_norm : ‖φ‖ = 1 := by
        have hsq : ‖φ‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq]
          have h1 : (∑ r : Fin 3, ((‖φ r‖ ^ 2 : ℝ) : ℂ)) = expectVal (1 : SpinOp 2) φ := by
            unfold expectVal
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Finset.sum_eq_single r]
            · simp [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
            · intro c _ hc; simp [Matrix.one_apply_ne (Ne.symm hc)]
            · intro h; exact absurd (Finset.mem_univ r) h
          have h2 : expectVal (1 : SpinOp 2) φ = expectVal (1 : SpinOp 2) ψ := by
            have hu := spinRot_conjTranspose_mul_self 2 b.1 (-θ)
            have hexp : ∀ (A : SpinOp 2) (v : SpinHilbert 2), expectVal A v = star v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by
              intro A v; unfold expectVal; simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
            have hφ_mv : φ.ofLp = spinRot 2 b.1 (-θ) *ᵥ ψ.ofLp := by
              ext r; simp [φ, Matrix.mulVec, dotProduct]
            rw [hexp, hexp, hφ_mv, Matrix.one_mulVec, Matrix.one_mulVec]
            have hstep : star (spinRot 2 b.1 (-θ) *ᵥ ψ.ofLp) ⬝ᵥ (spinRot 2 b.1 (-θ) *ᵥ ψ.ofLp) =
                star ψ.ofLp ⬝ᵥ (((spinRot 2 b.1 (-θ))ᴴ * spinRot 2 b.1 (-θ)) *ᵥ ψ.ofLp) := by
              simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.mul_apply,
                Matrix.conjTranspose_apply, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
                Finset.sum_congr rfl fun k _ ↦ by ring
            rw [hstep, hu, Matrix.one_mulVec]
          have h3 : expectVal (1 : SpinOp 2) ψ = 1 := by
            have hsqψ : ‖ψ‖ ^ 2 = 1 := by rw [hψ, one_pow]
            rw [EuclideanSpace.norm_sq_eq] at hsqψ
            have he : expectVal (1 : SpinOp 2) ψ = ((∑ r : Fin 3, ‖ψ r‖ ^ 2 : ℝ) : ℂ) := by
              unfold expectVal; push_cast
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [Finset.sum_eq_single r]
              · simp [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
              · intro c _ hc; simp [Matrix.one_apply_ne (Ne.symm hc)]
              · intro h; exact absurd (Finset.mem_univ r) h
            rw [he, hsqψ, Complex.ofReal_one]
          have hre := congr_arg Complex.re (h1.trans (h2.trans h3))
          simpa [Complex.re_sum, ← Complex.ofReal_pow] using hre
        nlinarith [norm_nonneg φ]
      have hφ2_norm : ‖φ 2‖ = 1 := by
        have hsq : ‖φ‖ ^ 2 = 1 := by rw [hφ_norm, one_pow]
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hφ0, hφ1, norm_zero, zero_pow (by norm_num),
          zero_add, zero_add] at hsq
        nlinarith [norm_nonneg (φ 2)]
      have heq0 : IsSU2EquivSpin1 ψ (psiAlpha 0) := by
        refine ⟨spinRot 2 b.1 (-θ) * spinRot 2 ezS2.1 0 * spinRot 2 ezS2.1 0, -Complex.arg (φ 2),
          ⟨b, ezS2, ezS2, -θ, 0, 0, rfl⟩, fun r ↦ ?_⟩
        rw [spinRot_zero, mul_one, mul_one]
        change Complex.exp (Complex.I * ((-Complex.arg (φ 2) : ℝ) : ℂ)) * φ r = psiAlpha 0 r
        fin_cases r
        · simp [hφ0, psiAlpha, dickeBasis]
        · simp [hφ1, psiAlpha, dickeBasis]
        · change Complex.exp (Complex.I * ((-Complex.arg (φ 2) : ℝ) : ℂ)) * φ 2 = psiAlpha 0 2
          simp only [psiAlpha, dickeBasis, Real.cos_zero, Real.sin_zero, Complex.ofReal_one,
            Complex.ofReal_zero, one_smul, zero_smul, add_zero, ↓reduceIte]
          have hpol := Complex.norm_mul_exp_arg_mul_I (φ 2)
          rw [hφ2_norm, Complex.ofReal_one, one_mul] at hpol
          conv_lhs => arg 2; rw [← hpol]
          rw [← Complex.exp_add]
          have : Complex.I * ((-Complex.arg (φ 2) : ℝ) : ℂ) + (Complex.arg (φ 2) : ℂ) * Complex.I = 0 := by
            push_cast; ring
          rw [this, Complex.exp_zero]
      exact (hα_uniq 0 ⟨⟨le_rfl, by positivity⟩, heq0⟩).symm
  constructor
  · rw [hneg_eq, ge_iff_le]
    rcases eq_or_lt_of_le hα_mem.1 with h0 | hpos
    · rw [← h0, hneg_zero]
    · exact (hstrict_of_pos hpos).le
  · rw [← hcoh_iff, hneg_eq]
    constructor
    · intro heq
      by_contra hne
      have hpos : 0 < α := lt_of_le_of_ne hα_mem.1 (Ne.symm hne)
      linarith [hstrict_of_pos hpos]
    · rintro rfl; exact hneg_zero

end Hudson
