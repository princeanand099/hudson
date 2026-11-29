/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import ChallengeDefs
import Hudson.Basic
import Hudson.SphereHarmonicLaplacian

/-!
# Sphere Specialization of Lemma 3.1

Proves `lemma_3_1_zero_locus_sphere`: every non-zero homogeneous harmonic polynomial
`P ∈ ℂ[x, y, z]` of degree `j ≥ 1` vanishes at some point `n₀ ∈ S²`.
-/

open scoped BigOperators
open MvPolynomial

/-! ### 5. 1D Unit-Phase ODE and Complete Proof of `lemma_3_1_zero_locus_sphere` -/

namespace Hudson

lemma hasDerivAt_integral_of_continuousOn_Ioo {f : ℝ → ℝ} {a b t0 t : ℝ}
    (hf : ContinuousOn f (Set.Ioo a b)) (ht0 : t0 ∈ Set.Ioo a b) (ht : t ∈ Set.Ioo a b) :
    HasDerivAt (fun s ↦ ∫ r in t0..s, f r) (f t) t := by
  let a' : ℝ := (a + min t0 t) / 2
  let b' : ℝ := (max t0 t + b) / 2
  have ha' : a < a' := by dsimp [a']; linarith [lt_min ht0.1 ht.1]
  have hb' : b' < b := by dsimp [b']; linarith [max_lt ht0.2 ht.2]
  have ha't0 : a' < t0 := by dsimp [a']; linarith [min_le_left t0 t, lt_min ht0.1 ht.1]
  have ha't : a' < t := by dsimp [a']; linarith [min_le_right t0 t, lt_min ht0.1 ht.1]
  have ht0b' : t0 < b' := by dsimp [b']; linarith [le_max_left t0 t, max_lt ht0.2 ht.2]
  have htb' : t < b' := by dsimp [b']; linarith [le_max_right t0 t, max_lt ht0.2 ht.2]
  let g : ℝ → ℝ := fun r ↦ f (max a' (min b' r))
  have hg_cont : Continuous g := by
    refine hf.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) fun r ↦ ?_
    refine ⟨lt_of_lt_of_le ha' (le_max_left _ _), ?_⟩
    exact lt_of_le_of_lt (max_le (by linarith) (min_le_left _ _)) hb'
  have hg_eq : ∀ r ∈ Set.Icc a' b', g r = f r := fun r hr ↦ by
    dsimp [g]; rw [min_eq_right hr.2, max_eq_right hr.1]
  have hd_g : HasDerivAt (fun s ↦ ∫ r in t0..s, g r) (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable t0 t)
      (hg_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds t)) hg_cont.continuousAt
  have hev : (fun s ↦ ∫ r in t0..s, f r) =ᶠ[nhds t] (fun s ↦ ∫ r in t0..s, g r) := by
    filter_upwards [isOpen_Ioo.mem_nhds (⟨ha't, htb'⟩ : t ∈ Set.Ioo a' b')] with s hs
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    have hr' : r ∈ Set.Icc a' b' := by
      have hmin : a' ≤ min t0 s := le_min ha't0.le hs.1.le
      have hmax : max t0 s ≤ b' := max_le ht0b'.le hs.2.le
      exact ⟨hmin.trans hr.1, hr.2.trans hmax⟩
    exact (hg_eq r hr').symm
  rw [hg_eq t ⟨ha't.le, htb'.le⟩] at hd_g
  exact hd_g.congr_of_eventuallyEq hev

lemma hasDerivAt_norm_of_ne_zero {h : ℝ → ℂ} {h' : ℂ} {t : ℝ}
    (hd : HasDerivAt h h' t) (hne : h t ≠ 0) :
    HasDerivAt (fun s ↦ ‖h s‖) ((h' * starRingEnd ℂ (h t)).re / ‖h t‖) t := by
  have hre : HasDerivAt (fun s ↦ (h s).re) h'.re t := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd
  have him : HasDerivAt (fun s ↦ (h s).im) h'.im t := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hd
  have hsq : HasDerivAt (fun s ↦ (h s).re ^ 2 + (h s).im ^ 2)
      (2 * (h' * starRingEnd ℂ (h t)).re) t := by
    have h1 := (hre.pow 2).add (him.pow 2)
    convert h1 using 1
    simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  have hpos : 0 < (h t).re ^ 2 + (h t).im ^ 2 := by
    have hnsq : ‖h t‖ ^ 2 = (h t).re ^ 2 + (h t).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have : 0 < ‖h t‖ := norm_pos_iff.mpr hne
    nlinarith
  have hrt := hsq.sqrt hpos.ne'
  have hfeq : (fun s ↦ Real.sqrt ((h s).re ^ 2 + (h s).im ^ 2)) = fun s ↦ ‖h s‖ := by
    funext s
    have : ‖h s‖ ^ 2 = (h s).re ^ 2 + (h s).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [← this, Real.sqrt_sq (norm_nonneg _)]
  rw [hfeq] at hrt
  convert hrt using 1
  have hnorm_pos : 0 < ‖h t‖ := norm_pos_iff.mpr hne
  have hrt_eq : Real.sqrt ((h t).re ^ 2 + (h t).im ^ 2) = ‖h t‖ := congr_fun hfeq t
  rw [hrt_eq]
  field_simp [hnorm_pos.ne']

lemma hasDerivAt_unit_phase_const {h h' : ℝ → ℂ} {t0 t : ℝ} {a b : ℝ}
    (ht0 : t0 ∈ Set.Ioo a b) (ht : t ∈ Set.Ioo a b)
    (hhd : ∀ s ∈ Set.Ioo a b, HasDerivAt h (h' s) s)
    (hne : ∀ s ∈ Set.Ioo a b, h s ≠ 0)
    (hh'_cont : ContinuousOn h' (Set.Ioo a b)) :
    HasDerivAt (fun s ↦ (h s / (‖h s‖ : ℂ)) *
        Complex.exp (-Complex.I * ((∫ r in t0..s, (h' r / h r).im : ℝ) : ℂ))) 0 t := by
  have hh_cont : ContinuousOn h (Set.Ioo a b) := fun s hs ↦ (hhd s hs).continuousAt.continuousWithinAt
  have hα_cont : ContinuousOn (fun r ↦ (h' r / h r).im) (Set.Ioo a b) :=
    Complex.continuous_im.comp_continuousOn (hh'_cont.div hh_cont hne)
  have hβ_deriv : HasDerivAt (fun s ↦ ∫ r in t0..s, (h' r / h r).im) ((h' t / h t).im) t :=
    hasDerivAt_integral_of_continuousOn_Ioo hα_cont ht0 ht
  have hn_deriv : HasDerivAt (fun s ↦ (‖h s‖ : ℂ))
      ((((h' t * starRingEnd ℂ (h t)).re / ‖h t‖ : ℝ) : ℂ)) t :=
    (hasDerivAt_norm_of_ne_zero (hhd t ht) (hne t ht)).ofReal_comp
  have hdiv_deriv := (hhd t ht).div hn_deriv (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hne t ht)))
  have hexp_deriv : HasDerivAt
      (fun s ↦ Complex.exp (-Complex.I * ((∫ r in t0..s, (h' r / h r).im : ℝ) : ℂ)))
      (Complex.exp (-Complex.I * ((∫ r in t0..t, (h' r / h r).im : ℝ) : ℂ)) *
        (-Complex.I * ((h' t / h t).im : ℂ))) t := by
    have h1 := hβ_deriv.ofReal_comp.const_mul (-Complex.I)
    exact h1.cexp
  have hprod := hdiv_deriv.mul hexp_deriv
  convert hprod using 1
  have hnorm_ne : (‖h t‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hne t ht))
  have hht_ne : h t ≠ 0 := hne t ht
  have hre_id : (((h' t * starRingEnd ℂ (h t)).re / ‖h t‖ : ℝ) : ℂ) / (‖h t‖ : ℂ) =
      ((h' t / h t).re : ℂ) := by
    have h1 : (h' t / h t).re = (h' t * starRingEnd ℂ (h t)).re / ‖h t‖ ^ 2 := by
      rw [Complex.div_re, Complex.normSq_eq_norm_sq, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    rw [h1]; push_cast; field_simp [hnorm_ne]
  have hreim : ((h' t / h t).re : ℂ) + ((h' t / h t).im : ℂ) * Complex.I = h' t / h t :=
    Complex.re_add_im (h' t / h t)
  have hmul : (h' t / h t) * h t = h' t := div_mul_cancel₀ _ hht_ne
  set E := Complex.exp (-Complex.I * ((∫ r in t0..t, (h' r / h r).im : ℝ) : ℂ))
  have hstep : (h' t * (‖h t‖ : ℂ) - h t * (((h' t * starRingEnd ℂ (h t)).re / ‖h t‖ : ℝ) : ℂ)) /
      (‖h t‖ : ℂ) ^ 2 * E +
      h t / (‖h t‖ : ℂ) * (E * (-Complex.I * ((h' t / h t).im : ℂ))) =
      (h' t - (((h' t / h t).re : ℂ) + ((h' t / h t).im : ℂ) * Complex.I) * h t) / (‖h t‖ : ℂ) * E := by
    have h2 : (((h' t * starRingEnd ℂ (h t)).re / ‖h t‖ : ℝ) : ℂ) =
        ((h' t / h t).re : ℂ) * (‖h t‖ : ℂ) := by
      rw [← hre_id, div_mul_cancel₀ _ hnorm_ne]
    rw [h2]; field_simp [hnorm_ne]; ring
  symm; simp only [Pi.div_apply]; rw [hstep, hreim, hmul, sub_self, zero_div, zero_mul]


noncomputable def spG (P : MvPolynomial (Fin 3) ℂ) (u φ : ℝ) : ℂ :=
  MvPolynomial.eval (spherePtC u φ) P

noncomputable def spGu (j : ℕ) (P : MvPolynomial (Fin 3) ℂ) (u φ : ℝ) : ℂ :=
  MvPolynomial.eval (spherePtC u φ) (polyMu j P) / ((1 - u ^ 2 : ℝ) : ℂ)

noncomputable def spGφ (P : MvPolynomial (Fin 3) ℂ) (u φ : ℝ) : ℂ :=
  MvPolynomial.eval (spherePtC u φ) (polyLPhi P)

noncomputable def spAlphaU (j : ℕ) (P : MvPolynomial (Fin 3) ℂ) (u φ : ℝ) : ℝ :=
  (spGu j P u φ / spG P u φ).im

noncomputable def spAlphaPhi (P : MvPolynomial (Fin 3) ℂ) (u φ : ℝ) : ℝ :=
  (spGφ P u φ / spG P u φ).im

noncomputable def spAlpha (j : ℕ) (P : MvPolynomial (Fin 3) ℂ) (u φ : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..u, spAlphaU j P s 0) + (∫ t in (0 : ℝ)..φ, spAlphaPhi P u t)


noncomputable def spEu (j : ℕ) (P : MvPolynomial (Fin 3) ℂ) (u φ : ℝ) : ℝ :=
  (MvPolynomial.eval (spherePtC u φ) (polyMu j P) * starRingEnd ℂ (spG P u φ)).im

noncomputable def spEφ (P : MvPolynomial (Fin 3) ℂ) (u φ : ℝ) : ℝ :=
  (spGφ P u φ * starRingEnd ℂ (spG P u φ)).im

set_option maxHeartbeats 1200000 in
lemma sp_step1_2
    (j : ℕ) (P : MvPolynomial (Fin 3) ℂ) (hhom : P.IsHomogeneous j)
    (hno : ∀ n0 : Sphere2, MvPolynomial.eval (fun i ↦ (n0.1 i : ℂ)) P ≠ 0) :
    (∀ u ∈ Set.Ioo (-1 : ℝ) 1, ∀ φ : ℝ,
        spG P u φ / (‖spG P u φ‖ : ℂ) =
          (spG P 0 0 / (‖spG P 0 0‖ : ℂ)) * Complex.exp (Complex.I * (spAlpha j P u φ : ℂ))) ∧
    (∀ u ∈ Set.Ioo (-1 : ℝ) 1, spAlpha j P u (2 * Real.pi) = spAlpha j P u 0) := by
  let g := spG P
  have hg_ne : ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ φ : ℝ, g u φ ≠ 0 := by
    intro u hu φ
    have hclamp : max (-1 : ℝ) (min 1 u) = u := by rw [min_eq_right hu.2, max_eq_right hu.1]
    have hpt : (fun i ↦ ((spherePtS2 u φ).1 i : ℂ)) = spherePtC u φ := by
      ext i; fin_cases i <;> simp [spherePtS2, spherePtVec, spherePtC, mkVec3, hclamp]
    have := hno (spherePtS2 u φ)
    rwa [hpt] at this
  have hg_cont : Continuous (Function.uncurry g) := continuous_eval_spherePtC P
  let gu := spGu j P
  let gφ := spGφ P
  let αu := spAlphaU j P
  let αφ := spAlphaPhi P
  let α := spAlpha j P
  have hgu_cont : ∀ φ : ℝ, ContinuousOn (fun u ↦ gu u φ) (Set.Ioo (-1 : ℝ) 1) := by
    intro φ
    refine ((continuous_eval_spherePtC (polyMu j P)).comp
      (continuous_id.prodMk continuous_const)).continuousOn.div
      (Complex.continuous_ofReal.comp (continuous_const.sub (continuous_id.pow 2))).continuousOn
      fun u hu ↦ Complex.ofReal_ne_zero.mpr (by nlinarith [hu.1, hu.2] : 1 - u ^ 2 ≠ 0)
  have hgφ_cont : Continuous (Function.uncurry gφ) := continuous_eval_spherePtC (polyLPhi P)
  have hαφ_cont : ContinuousOn (Function.uncurry αφ) (Set.Icc (-1 : ℝ) 1 ×ˢ Set.univ) :=
    Complex.continuous_im.comp_continuousOn
      (hgφ_cont.continuousOn.div hg_cont.continuousOn fun p hp ↦ hg_ne p.1 hp.1 p.2)
  -- Step 1: Global polar representation `g u φ / ‖g u φ‖ = (g 0 0 / ‖g 0 0‖) * exp(i α(u, φ))`.
  have hpolar : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, ∀ φ : ℝ,
      g u φ / (‖g u φ‖ : ℂ) = (g 0 0 / (‖g 0 0‖ : ℂ)) * Complex.exp (Complex.I * (α u φ : ℂ)) := by
    intro u hu φ
    -- Along `φ` at fixed `u`:
    have hphi_const : ∀ t : ℝ,
        (g u t / (‖g u t‖ : ℂ)) * Complex.exp (-Complex.I * ((∫ r in (0 : ℝ)..t, αφ u r : ℝ) : ℂ)) =
        g u 0 / (‖g u 0‖ : ℂ) := by
      have hderiv : ∀ t : ℝ, HasDerivAt
          (fun s ↦ (g u s / (‖g u s‖ : ℂ)) *
            Complex.exp (-Complex.I * ((∫ r in (0 : ℝ)..s, αφ u r : ℝ) : ℂ))) 0 t := by
        intro t
        have ha : (-|t| - 1 : ℝ) < 0 := by linarith [abs_nonneg t]
        have hb : (0 : ℝ) < |t| + 1 := by linarith [abs_nonneg t]
        have ht_in : t ∈ Set.Ioo (-|t| - 1) (|t| + 1) := by
          have := le_abs_self t; have := neg_le_abs t; constructor <;> linarith
        exact hasDerivAt_unit_phase_const (h := fun s ↦ g u s) (h' := fun s ↦ gφ u s)
          ⟨ha, hb⟩ ht_in (fun s _ ↦ hasDerivAt_eval_spherePtC_phi P u s)
          (fun s _ ↦ hg_ne u ⟨hu.1.le, hu.2.le⟩ s)
          (hgφ_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
      intro t
      have hc := is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
        (fun s ↦ (hderiv s).deriv) t 0
      simpa using hc
    -- Along `u` at `φ = 0`:
    have hu_const :
        (g u 0 / (‖g u 0‖ : ℂ)) * Complex.exp (-Complex.I * ((∫ s in (0 : ℝ)..u, αu s 0 : ℝ) : ℂ)) =
        g 0 0 / (‖g 0 0‖ : ℂ) := by
      have hderiv : ∀ s ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt
          (fun r ↦ (g r 0 / (‖g r 0‖ : ℂ)) *
            Complex.exp (-Complex.I * ((∫ w in (0 : ℝ)..r, αu w 0 : ℝ) : ℂ))) 0 s :=
        fun s hs ↦ hasDerivAt_unit_phase_const (h := fun r ↦ g r 0) (h' := fun r ↦ gu r 0)
          ⟨by norm_num, by norm_num⟩ hs (fun r hr ↦ hasDerivAt_eval_spherePtC_u hhom hr 0)
          (fun r hr ↦ hg_ne r ⟨hr.1.le, hr.2.le⟩ 0) (hgu_cont 0)
      have hc := Convex.is_const_of_fderivWithin_eq_zero (convex_Ioo (-1 : ℝ) 1)
        (f := fun r ↦ (g r 0 / (‖g r 0‖ : ℂ)) *
          Complex.exp (-Complex.I * ((∫ w in (0 : ℝ)..r, αu w 0 : ℝ) : ℂ)))
        (fun s hs ↦ (hderiv s hs).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by
          rw [fderivWithin_of_isOpen isOpen_Ioo hs, (hderiv s hs).hasFDerivAt.fderiv]
          ext; simp)
        hu (show (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 from ⟨by norm_num, by norm_num⟩)
      simpa using hc
    have h1 := hphi_const φ
    have h2 : g u φ / (‖g u φ‖ : ℂ) =
        (g u 0 / (‖g u 0‖ : ℂ)) * Complex.exp (Complex.I * ((∫ r in (0 : ℝ)..φ, αφ u r : ℝ) : ℂ)) := by
      calc g u φ / (‖g u φ‖ : ℂ)
          = ((g u φ / (‖g u φ‖ : ℂ)) *
              Complex.exp (-Complex.I * ((∫ r in (0 : ℝ)..φ, αφ u r : ℝ) : ℂ))) *
              Complex.exp (Complex.I * ((∫ r in (0 : ℝ)..φ, αφ u r : ℝ) : ℂ)) := by
              rw [mul_assoc, ← Complex.exp_add]; ring_nf; simp
        _ = (g u 0 / (‖g u 0‖ : ℂ)) * Complex.exp (Complex.I * ((∫ r in (0 : ℝ)..φ, αφ u r : ℝ) : ℂ)) := by
              rw [h1]
    have h3 : g u 0 / (‖g u 0‖ : ℂ) =
        (g 0 0 / (‖g 0 0‖ : ℂ)) * Complex.exp (Complex.I * ((∫ s in (0 : ℝ)..u, αu s 0 : ℝ) : ℂ)) := by
      calc g u 0 / (‖g u 0‖ : ℂ)
          = ((g u 0 / (‖g u 0‖ : ℂ)) *
              Complex.exp (-Complex.I * ((∫ s in (0 : ℝ)..u, αu s 0 : ℝ) : ℂ))) *
              Complex.exp (Complex.I * ((∫ s in (0 : ℝ)..u, αu s 0 : ℝ) : ℂ)) := by
              rw [mul_assoc, ← Complex.exp_add]; ring_nf; simp
        _ = (g 0 0 / (‖g 0 0‖ : ℂ)) * Complex.exp (Complex.I * ((∫ s in (0 : ℝ)..u, αu s 0 : ℝ) : ℂ)) := by
              rw [hu_const]
    rw [h2, h3, mul_assoc, ← Complex.exp_add]
    congr 2; dsimp [α, spAlpha, spAlpha]; push_cast; ring
  -- Step 2: `2π`-periodicity of `α` in `φ` (`∫_0^{2π} αφ(u, t) dt = 0` for all `u ∈ [-1, 1]`).
  have hwind_zero : ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∫ t in (0 : ℝ)..(2 * Real.pi), αφ u t = 0 := by
    let W : ℝ → ℝ := fun u ↦ ∫ t in (0 : ℝ)..(2 * Real.pi), αφ u t
    have hW_int : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, ∃ k : ℤ, W u = (k : ℝ) * (2 * Real.pi) := by
      intro u hu
      have hp0 := hpolar u hu 0
      have hp2 := hpolar u hu (2 * Real.pi)
      have hg_per : g u (2 * Real.pi) = g u 0 := by
        dsimp [g, spG, spG]; rw [show (2 * Real.pi : ℝ) = 0 + 2 * Real.pi by ring, spherePtC_add_two_pi]
      rw [hg_per] at hp2
      have hbase_ne : g 0 0 / (‖g 0 0‖ : ℂ) ≠ 0 :=
        div_ne_zero (hg_ne 0 ⟨by norm_num, by norm_num⟩ 0)
          (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hg_ne 0 ⟨by norm_num, by norm_num⟩ 0)))
      have hexp_eq : Complex.exp (Complex.I * (α u (2 * Real.pi) : ℂ)) =
          Complex.exp (Complex.I * (α u 0 : ℂ)) := mul_left_cancel₀ hbase_ne (hp2.symm.trans hp0)
      have hexp1 : Complex.exp (Complex.I * ((α u (2 * Real.pi) - α u 0 : ℝ) : ℂ)) = 1 := by
        rw [Complex.ofReal_sub, mul_sub, Complex.exp_sub, hexp_eq, div_self (Complex.exp_ne_zero _)]
      rw [Complex.exp_eq_one_iff] at hexp1
      obtain ⟨k, hk⟩ := hexp1
      refine ⟨k, ?_⟩
      have him := congr_arg Complex.im hk
      simp at him
      have hdiff : α u (2 * Real.pi) - α u 0 = W u := by dsimp [α, spAlpha, W]; simp; rfl
      linarith
    have hW1 : W 1 = 0 := by
      dsimp [W, αφ, spAlphaPhi, gφ, spGφ, spGφ]
      have h0 : ∀ t : ℝ, MvPolynomial.eval (spherePtC 1 t) (polyLPhi P) = 0 := fun t ↦ by
        simp [polyLPhi, spherePtC]
      simp [h0]
    -- `W` is continuous on `[-1, 1]` by uniform continuity of `αφ` on `[-1, 1] × [0, 2π]`.
    have hW_cont : ContinuousOn W (Set.Icc (-1 : ℝ) 1) := by
      rw [Metric.continuousOn_iff]
      intro u0 hu0 ε hε
      have huc : UniformContinuousOn (Function.uncurry αφ)
          (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
        (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
          (hαφ_cont.mono fun p hp ↦ ⟨hp.1, trivial⟩)
      rw [Metric.uniformContinuousOn_iff] at huc
      have h2pi_pos : (0 : ℝ) < 2 * Real.pi + 1 := by positivity
      obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / (2 * Real.pi + 1)) (div_pos hε h2pi_pos)
      refine ⟨δ, hδ_pos, fun u hu hdist ↦ ?_⟩
      rw [Real.dist_eq] at hdist ⊢
      have hint_u : IntervalIntegrable (fun t ↦ αφ u t) MeasureTheory.volume 0 (2 * Real.pi) :=
        (hαφ_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun t _ ↦ ⟨hu, trivial⟩)).intervalIntegrable
      have hint_u0 : IntervalIntegrable (fun t ↦ αφ u0 t) MeasureTheory.volume 0 (2 * Real.pi) :=
        (hαφ_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun t _ ↦ ⟨hu0, trivial⟩)).intervalIntegrable
      have hsub : W u - W u0 = ∫ t in (0 : ℝ)..(2 * Real.pi), (αφ u t - αφ u0 t) :=
        (intervalIntegral.integral_sub hint_u hint_u0).symm
      rw [hsub]
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2 * Real.pi) (C := ε / (2 * Real.pi + 1))
        (f := fun t ↦ αφ u t - αφ u0 t) fun t ht ↦ ?_
      · rw [Real.norm_eq_abs, sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hle
        have h1 : ε / (2 * Real.pi + 1) * (2 * Real.pi) < ε := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ h2pi_pos]; nlinarith [Real.pi_pos]
        linarith
      · rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at ht
        have ht_mem : t ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := ⟨ht.1.le, ht.2⟩
        have hp_dist : dist (u, t) (u0, t) < δ := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]; exact hdist
        simpa [Function.uncurry, Real.dist_eq, Real.norm_eq_abs] using
          (hδ (u, t) ⟨hu, ht_mem⟩ (u0, t) ⟨hu0, ht_mem⟩ hp_dist).le
    -- Since `W(1) = 0` and `W` takes discrete values `2π ℤ` on `(-1, 1)`, `W = 0` on `[-1, 1]`.
    have hW_zero_Ioo : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, W u = 0 := by
      have hconst : ∀ u1 ∈ Set.Ioo (-1 : ℝ) 1, ∀ u2 ∈ Set.Ioo (-1 : ℝ) 1, W u1 = W u2 := by
        intro u1 hu1 u2 hu2
        by_contra hne
        -- Connectedness of `Ioo (-1) 1`: `{u ∈ Ioo (-1) 1 | W u = W u1}` is clopen in `Ioo (-1) 1`.
        have hopen1 : IsOpen {x : Set.Ioo (-1 : ℝ) 1 | W x.1 = W u1} := by
          have heq : {x : Set.Ioo (-1 : ℝ) 1 | W x.1 = W u1} =
              {x : Set.Ioo (-1 : ℝ) 1 | |W x.1 - W u1| < Real.pi} := by
            ext ⟨x, hx⟩; simp only [Set.mem_setOf_eq]
            constructor
            · intro h; rw [h, sub_self, abs_zero]; exact Real.pi_pos
            · intro hlt
              obtain ⟨k1, hk1⟩ := hW_int x hx
              obtain ⟨k2, hk2⟩ := hW_int u1 hu1
              rw [hk1, hk2] at hlt ⊢
              have hsub : ((k1 - k2 : ℤ) : ℝ) * (2 * Real.pi) = (k1 : ℝ) * (2 * Real.pi) - (k2 : ℝ) * (2 * Real.pi) := by
                push_cast; ring
              rw [← hsub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hlt
              have hkabs : |(k1 - k2 : ℤ)| < 1 := by
                have h1 : |((k1 - k2 : ℤ) : ℝ)| < 1 := by nlinarith [Real.pi_pos]
                exact_mod_cast h1
              have : k1 = k2 := by rcases abs_lt.mp hkabs with ⟨_, _⟩; omega
              rw [this]
          rw [heq]
          have hW_sub : Continuous (fun x : Set.Ioo (-1 : ℝ) 1 ↦ W x.1) :=
            (hW_cont.mono Set.Ioo_subset_Icc_self).comp_continuous continuous_subtype_val (fun x ↦ x.2)
          exact isOpen_lt (hW_sub.sub continuous_const).abs continuous_const
        have hopen2 : IsOpen {x : Set.Ioo (-1 : ℝ) 1 | W x.1 ≠ W u1} := by
          have hW_sub : Continuous (fun x : Set.Ioo (-1 : ℝ) 1 ↦ W x.1) :=
            (hW_cont.mono Set.Ioo_subset_Icc_self).comp_continuous continuous_subtype_val (fun x ↦ x.2)
          exact isOpen_ne_fun hW_sub continuous_const
        haveI : ConnectedSpace (Set.Ioo (-1 : ℝ) 1) :=
          Subtype.connectedSpace ⟨⟨0, by norm_num, by norm_num⟩, (convex_Ioo (-1 : ℝ) 1).isPreconnected⟩
        have hclopen : IsClopen {x : Set.Ioo (-1 : ℝ) 1 | W x.1 = W u1} :=
          ⟨by rw [← isOpen_compl_iff]; exact hopen2, hopen1⟩
        have huniv := IsClopen.eq_univ hclopen ⟨⟨u1, hu1⟩, rfl⟩
        have hmem : (⟨u2, hu2⟩ : Set.Ioo (-1 : ℝ) 1) ∈ {x : Set.Ioo (-1 : ℝ) 1 | W x.1 = W u1} := by
          rw [huniv]; trivial
        exact hne hmem.symm
      intro u hu
      have hlim := (Metric.continuousOn_iff.mp hW_cont 1 ⟨by norm_num, le_rfl⟩) Real.pi Real.pi_pos
      obtain ⟨δ, hδ_pos, hδ⟩ := hlim
      set u' : ℝ := max 0 (1 - δ / 2)
      have hu'_in : u' ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [le_max_left (0 : ℝ) (1 - δ / 2)],
        max_lt zero_lt_one (by linarith)⟩
      have hdist : dist u' 1 < δ := by
        rw [Real.dist_eq, abs_of_neg (by linarith [hu'_in.2])]
        linarith [le_max_right (0 : ℝ) (1 - δ / 2)]
      have hnear := hδ u' ⟨hu'_in.1.le, hu'_in.2.le⟩ hdist
      rw [hW1, Real.dist_eq, sub_zero] at hnear
      obtain ⟨k, hk⟩ := hW_int u' hu'_in
      rw [hk, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hnear
      have hk0 : k = 0 := by
        have h1 : |(k : ℝ)| < 1 := by nlinarith [Real.pi_pos]
        have h2 : |k| < 1 := by exact_mod_cast h1
        rcases abs_lt.mp h2 with ⟨_, _⟩; omega
      rw [hconst u hu u' hu'_in, hk, hk0]; simp
    intro u hu
    by_cases h1 : u = 1
    · rw [h1]; exact hW1
    · by_cases hm1 : u = -1
      · rw [hm1]
        have h0 : ∀ t : ℝ, MvPolynomial.eval (spherePtC (-1) t) (polyLPhi P) = 0 := fun t ↦ by
          simp [polyLPhi, spherePtC]
        dsimp [W, αφ, spAlphaPhi, gφ, spGφ, spGφ]; simp [h0]
      · exact hW_zero_Ioo u ⟨lt_of_le_of_ne hu.1 (Ne.symm hm1), lt_of_le_of_ne hu.2 h1⟩
  have hα_per : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, α u (2 * Real.pi) = α u 0 := fun u hu ↦ by
    dsimp [α, spAlpha, spAlpha]; rw [hwind_zero u ⟨hu.1.le, hu.2.le⟩, intervalIntegral.integral_same]
  exact ⟨hpolar, hα_per⟩

private lemma integral_inv_sqrt_one_sub_sq (a b : ℝ) (ha : -1 < a) (hab : a ≤ b) (hb : b < 1) :
    ∫ s in a..b, (1 / Real.sqrt (1 - s ^ 2)) = Real.arcsin b - Real.arcsin a := by
  have hcont : ContinuousOn (fun s : ℝ ↦ 1 / Real.sqrt (1 - s ^ 2)) (Set.Icc a b) := by
    refine continuousOn_const.div
      (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))).continuousOn
      fun s hs ↦ (Real.sqrt_pos.mpr (by nlinarith [ha, hb, hs.1, hs.2])).ne'
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := Real.arcsin)
    (fun s hs ↦ by
      rw [Set.uIcc_of_le hab] at hs
      have hd := Real.hasDerivAt_arcsin (x := s) (by linarith [ha, hs.1]) (by linarith [hb, hs.2])
      simpa [one_div] using hd)
    (hcont.intervalIntegrable_of_Icc hab)

set_option maxHeartbeats 800000 in
private lemma sp_step3
    (j : ℕ) (P : MvPolynomial (Fin 3) ℂ) (hhom : P.IsHomogeneous j)
    (hno : ∀ n0 : Sphere2, MvPolynomial.eval (fun i ↦ (n0.1 i : ℂ)) P ≠ 0)
    (hpolar : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, ∀ φ : ℝ,
        spG P u φ / (‖spG P u φ‖ : ℂ) =
          (spG P 0 0 / (‖spG P 0 0‖ : ℂ)) * Complex.exp (Complex.I * (spAlpha j P u φ : ℂ))) :
    ∀ u ∈ Set.Ioo (-1 : ℝ) 1, ∀ φ : ℝ,
      HasDerivAt (fun s ↦ spAlpha j P s φ) (spAlphaU j P u φ) u := by
  let g := spG P
  have hg_ne : ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ φ : ℝ, g u φ ≠ 0 := by
    intro u hu φ
    have hclamp : max (-1 : ℝ) (min 1 u) = u := by rw [min_eq_right hu.2, max_eq_right hu.1]
    have hpt : (fun i ↦ ((spherePtS2 u φ).1 i : ℂ)) = spherePtC u φ := by
      ext i; fin_cases i <;> simp [spherePtS2, spherePtVec, spherePtC, mkVec3, hclamp]
    have := hno (spherePtS2 u φ)
    rwa [hpt] at this
  have hg_cont : Continuous (Function.uncurry g) := continuous_eval_spherePtC P
  let gu := spGu j P
  let gφ := spGφ P
  let αu := spAlphaU j P
  let αφ := spAlphaPhi P
  let α := spAlpha j P
  have hgu_cont : ∀ φ : ℝ, ContinuousOn (fun u ↦ gu u φ) (Set.Ioo (-1 : ℝ) 1) := by
    intro φ
    refine ((continuous_eval_spherePtC (polyMu j P)).comp
      (continuous_id.prodMk continuous_const)).continuousOn.div
      (Complex.continuous_ofReal.comp (continuous_const.sub (continuous_id.pow 2))).continuousOn
      fun u hu ↦ Complex.ofReal_ne_zero.mpr (by nlinarith [hu.1, hu.2] : 1 - u ^ 2 ≠ 0)
  have hgφ_cont : Continuous (Function.uncurry gφ) := continuous_eval_spherePtC (polyLPhi P)
  have hαφ_cont : ContinuousOn (Function.uncurry αφ) (Set.Icc (-1 : ℝ) 1 ×ˢ Set.univ) :=
    Complex.continuous_im.comp_continuousOn
      (hgφ_cont.continuousOn.div hg_cont.continuousOn fun p hp ↦ hg_ne p.1 hp.1 p.2)
  intro u hu φ
  let γ : ℝ → ℝ := fun s ↦ α 0 φ + ∫ r in (0 : ℝ)..s, αu r φ
  have hγ_deriv : ∀ s ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt γ (αu s φ) s := by
    intro s hs
    have hαu_cont : ContinuousOn (fun r ↦ αu r φ) (Set.Ioo (-1 : ℝ) 1) :=
      Complex.continuous_im.comp_continuousOn
        ((hgu_cont φ).div (hg_cont.comp (continuous_id.prodMk continuous_const)).continuousOn
          fun r hr ↦ hg_ne r ⟨hr.1.le, hr.2.le⟩ φ)
    have h0_mem : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hd := hasDerivAt_integral_of_continuousOn_Ioo hαu_cont h0_mem hs
    simpa [γ] using hd.const_add (α 0 φ)
  have hγ_polar : ∀ s ∈ Set.Ioo (-1 : ℝ) 1,
      g s φ / (‖g s φ‖ : ℂ) = (g 0 0 / (‖g 0 0‖ : ℂ)) * Complex.exp (Complex.I * (γ s : ℂ)) := by
    intro s hs
    have hd : ∀ r ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt
        (fun w ↦ (g w φ / (‖g w φ‖ : ℂ)) *
          Complex.exp (-Complex.I * ((∫ v in (0 : ℝ)..w, αu v φ : ℝ) : ℂ))) 0 r :=
      fun r hr ↦ hasDerivAt_unit_phase_const (h := fun w ↦ g w φ) (h' := fun w ↦ gu w φ)
        ⟨by norm_num, by norm_num⟩ hr (fun w hw ↦ hasDerivAt_eval_spherePtC_u hhom hw φ)
        (fun w hw ↦ hg_ne w ⟨hw.1.le, hw.2.le⟩ φ) (hgu_cont φ)
    have hc := Convex.is_const_of_fderivWithin_eq_zero (convex_Ioo (-1 : ℝ) 1)
      (f := fun w ↦ (g w φ / (‖g w φ‖ : ℂ)) *
        Complex.exp (-Complex.I * ((∫ v in (0 : ℝ)..w, αu v φ : ℝ) : ℂ)))
      (fun r hr ↦ (hd r hr).differentiableAt.differentiableWithinAt)
      (fun r hr ↦ by
        rw [fderivWithin_of_isOpen isOpen_Ioo hr, (hd r hr).hasFDerivAt.fderiv]
        ext; simp)
      hs (show (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 from ⟨by norm_num, by norm_num⟩)
    simp only [intervalIntegral.integral_same, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      mul_one] at hc
    have hp0 := hpolar 0 ⟨by norm_num, by norm_num⟩ φ
    calc g s φ / (‖g s φ‖ : ℂ)
        = ((g s φ / (‖g s φ‖ : ℂ)) *
            Complex.exp (-Complex.I * ((∫ v in (0 : ℝ)..s, αu v φ : ℝ) : ℂ))) *
            Complex.exp (Complex.I * ((∫ v in (0 : ℝ)..s, αu v φ : ℝ) : ℂ)) := by
            rw [mul_assoc, ← Complex.exp_add]; ring_nf; simp
      _ = (g 0 φ / (‖g 0 φ‖ : ℂ)) * Complex.exp (Complex.I * ((∫ v in (0 : ℝ)..s, αu v φ : ℝ) : ℂ)) := by
            rw [hc]
      _ = (g 0 0 / (‖g 0 0‖ : ℂ)) * Complex.exp (Complex.I * (γ s : ℂ)) := by
            rw [hp0, mul_assoc, ← Complex.exp_add]; congr 2; dsimp [γ]; push_cast; ring
  have hα_eq_γ : ∀ s ∈ Set.Ioo (-1 : ℝ) 1, α s φ = γ s := by
    have hdiff_int : ∀ s ∈ Set.Ioo (-1 : ℝ) 1, ∃ k : ℤ, α s φ - γ s = (k : ℝ) * (2 * Real.pi) := by
      intro s hs
      have hbase_ne : g 0 0 / (‖g 0 0‖ : ℂ) ≠ 0 :=
        div_ne_zero (hg_ne 0 ⟨by norm_num, by norm_num⟩ 0)
          (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hg_ne 0 ⟨by norm_num, by norm_num⟩ 0)))
      have heq := mul_left_cancel₀ hbase_ne ((hpolar s hs φ).symm.trans (hγ_polar s hs))
      have h1 : Complex.exp (Complex.I * ((α s φ - γ s : ℝ) : ℂ)) = 1 := by
        rw [Complex.ofReal_sub, mul_sub, Complex.exp_sub, heq, div_self (Complex.exp_ne_zero _)]
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      refine ⟨k, ?_⟩
      have him := congr_arg Complex.im hk
      simp at him; linarith
    have hα_cont_s : ContinuousOn (fun s ↦ α s φ) (Set.Ioo (-1 : ℝ) 1) := by
      have h1 : ContinuousOn (fun s ↦ ∫ r in (0 : ℝ)..s, αu r 0) (Set.Ioo (-1 : ℝ) 1) := by
        intro s hs
        have hαu0_cont : ContinuousOn (fun r ↦ αu r 0) (Set.Ioo (-1 : ℝ) 1) :=
          Complex.continuous_im.comp_continuousOn
            ((hgu_cont 0).div (hg_cont.comp (continuous_id.prodMk continuous_const)).continuousOn
              fun r hr ↦ hg_ne r ⟨hr.1.le, hr.2.le⟩ 0)
        have h0_mem : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
        exact (hasDerivAt_integral_of_continuousOn_Ioo hαu0_cont h0_mem hs).continuousAt.continuousWithinAt
      have h2 : ContinuousOn (fun s ↦ ∫ t in (0 : ℝ)..φ, αφ s t) (Set.Ioo (-1 : ℝ) 1) := by
        rw [Metric.continuousOn_iff]
        intro u0 hu0 ε hε
        let a0 := min 0 φ
        let b0 := max 0 φ
        have huc : UniformContinuousOn (Function.uncurry αφ)
            (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc a0 b0) :=
          (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
            (hαφ_cont.mono fun p hp ↦ ⟨hp.1, trivial⟩)
        rw [Metric.uniformContinuousOn_iff] at huc
        have hlen_pos : 0 < |φ| + 1 := by positivity
        obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / (|φ| + 1)) (div_pos hε hlen_pos)
        refine ⟨δ, hδ_pos, fun s hs hdist ↦ ?_⟩
        rw [Real.dist_eq] at hdist ⊢
        have hint_s : IntervalIntegrable (fun t ↦ αφ s t) MeasureTheory.volume 0 φ :=
          (hαφ_cont.comp (continuous_const.prodMk continuous_id).continuousOn
            (fun t _ ↦ ⟨⟨hs.1.le, hs.2.le⟩, trivial⟩)).intervalIntegrable
        have hint_u0 : IntervalIntegrable (fun t ↦ αφ u0 t) MeasureTheory.volume 0 φ :=
          (hαφ_cont.comp (continuous_const.prodMk continuous_id).continuousOn
            (fun t _ ↦ ⟨⟨hu0.1.le, hu0.2.le⟩, trivial⟩)).intervalIntegrable
        rw [← intervalIntegral.integral_sub hint_s hint_u0]
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := φ) (C := ε / (|φ| + 1))
          (f := fun t ↦ αφ s t - αφ u0 t) fun t ht ↦ ?_
        · rw [Real.norm_eq_abs, sub_zero] at hle
          have h1' : ε / (|φ| + 1) * |φ| < ε := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ hlen_pos]; nlinarith [abs_nonneg φ]
          linarith
        · have ht_mem : t ∈ Set.Icc a0 b0 := Set.Ioc_subset_Icc_self ht
          have hp_dist : dist (s, t) (u0, t) < δ := by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]; exact hdist
          simpa [Function.uncurry, Real.dist_eq, Real.norm_eq_abs] using
            (hδ (s, t) ⟨⟨hs.1.le, hs.2.le⟩, ht_mem⟩ (u0, t) ⟨⟨hu0.1.le, hu0.2.le⟩, ht_mem⟩ hp_dist).le
      exact h1.add h2
    have hγ_cont_s : ContinuousOn γ (Set.Ioo (-1 : ℝ) 1) :=
      fun s hs ↦ (hγ_deriv s hs).continuousAt.continuousWithinAt
    have hsub_cont : Continuous (fun x : Set.Ioo (-1 : ℝ) 1 ↦ α x.1 φ - γ x.1) :=
      (hα_cont_s.sub hγ_cont_s).comp_continuous continuous_subtype_val (fun x ↦ x.2)
    haveI : ConnectedSpace (Set.Ioo (-1 : ℝ) 1) :=
      Subtype.connectedSpace ⟨⟨0, by norm_num, by norm_num⟩, (convex_Ioo (-1 : ℝ) 1).isPreconnected⟩
    have hopen : IsOpen {x : Set.Ioo (-1 : ℝ) 1 | α x.1 φ - γ x.1 = 0} := by
      have heq : {x : Set.Ioo (-1 : ℝ) 1 | α x.1 φ - γ x.1 = 0} =
          {x : Set.Ioo (-1 : ℝ) 1 | |α x.1 φ - γ x.1| < Real.pi} := by
        ext ⟨x, hx⟩; simp only [Set.mem_setOf_eq]
        constructor
        · intro h; rw [h, abs_zero]; exact Real.pi_pos
        · intro hlt
          obtain ⟨k, hk⟩ := hdiff_int x hx
          rw [hk, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hlt
          have hk0 : k = 0 := by
            have h1 : |(k : ℝ)| < 1 := by nlinarith [Real.pi_pos]
            have h2 : |k| < 1 := by exact_mod_cast h1
            rcases abs_lt.mp h2 with ⟨_, _⟩; omega
          rw [hk, hk0]; simp
      rw [heq]; exact isOpen_lt hsub_cont.abs continuous_const
    have hclopen : IsClopen {x : Set.Ioo (-1 : ℝ) 1 | α x.1 φ - γ x.1 = 0} :=
      ⟨by rw [← isOpen_compl_iff]; exact isOpen_ne_fun hsub_cont continuous_const, hopen⟩
    have h0_mem : (⟨0, by norm_num, by norm_num⟩ : Set.Ioo (-1 : ℝ) 1) ∈
        {x : Set.Ioo (-1 : ℝ) 1 | α x.1 φ - γ x.1 = 0} := by
      simp [γ]
    have huniv := IsClopen.eq_univ hclopen ⟨_, h0_mem⟩
    intro s hs
    have hmem : (⟨s, hs⟩ : Set.Ioo (-1 : ℝ) 1) ∈ {x : Set.Ioo (-1 : ℝ) 1 | α x.1 φ - γ x.1 = 0} := by
      rw [huniv]; trivial
    exact sub_eq_zero.mp hmem
  exact (hγ_deriv u hu).congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hu) hα_eq_γ)

private lemma sp_step4_u_bound
    (j : ℕ) (P : MvPolynomial (Fin 3) ℂ) (hhom : P.IsHomogeneous j)
    (hno : ∀ n0 : Sphere2, MvPolynomial.eval (fun i ↦ (n0.1 i : ℂ)) P ≠ 0) :
    ∃ M1 : ℝ, 0 ≤ M1 ∧ ∀ u ∈ Set.Ioo (-1 : ℝ) 1,
      |∫ s in (0 : ℝ)..u, spAlphaU j P s 0| ≤ M1 := by
  have hg_ne : ∀ u ∈ Set.Icc (-1 : ℝ) 1, spG P u 0 ≠ 0 := by
    intro u hu
    have hclamp : max (-1 : ℝ) (min 1 u) = u := by rw [min_eq_right hu.2, max_eq_right hu.1]
    have hpt : (fun i ↦ ((spherePtS2 u 0).1 i : ℂ)) = spherePtC u 0 := by
      ext i; fin_cases i <;> simp [spherePtS2, spherePtVec, spherePtC, mkVec3, hclamp]
    have := hno (spherePtS2 u 0)
    rwa [hpt] at this
  have hg_cont : Continuous (fun s : ℝ ↦ ‖spG P s 0‖) := by
    have h1 : Continuous (fun s : ℝ ↦ Function.uncurry (spG P) (s, (0 : ℝ))) :=
      (continuous_eval_spherePtC P).comp (continuous_id.prodMk continuous_const)
    exact h1.norm
  obtain ⟨sMin, hsMin_mem, hsMin⟩ := isCompact_Icc.exists_isMinOn
    (s := Set.Icc (-1 : ℝ) 1) ⟨0, by norm_num, by norm_num⟩ hg_cont.continuousOn
  set m : ℝ := ‖spG P sMin 0‖
  have hm_pos : 0 < m := norm_pos_iff.mpr (hg_ne sMin hsMin_mem)
  have hge_m : ∀ s ∈ Set.Icc (-1 : ℝ) 1, m ≤ ‖spG P s 0‖ := fun s hs ↦ hsMin hs
  obtain ⟨C, hC_nonneg, hC_bound⟩ := norm_eval_polyMu_le hhom
  refine ⟨(C / m) * (Real.pi / 2), by positivity, fun u hu ↦ ?_⟩
  have hle_pt : ∀ s ∈ Set.uIoc (0 : ℝ) u, ‖spAlphaU j P s 0‖ ≤ (C / m) * (1 / Real.sqrt (1 - s ^ 2)) := by
    intro s hs
    have hs_in : s ∈ Set.Ioo (-1 : ℝ) 1 := by
      rcases le_total 0 u with h0u | hu0
      · rw [Set.uIoc_of_le h0u] at hs; exact ⟨by linarith [hs.1], lt_of_le_of_lt hs.2 hu.2⟩
      · rw [Set.uIoc_of_ge hu0] at hs; exact ⟨lt_of_lt_of_le hu.1 hs.1.le, by linarith [hs.2]⟩
    have h1s_pos : 0 < 1 - s ^ 2 := by nlinarith [hs_in.1, hs_in.2]
    have hrt_pos : 0 < Real.sqrt (1 - s ^ 2) := Real.sqrt_pos.mpr h1s_pos
    have hgn : m ≤ ‖spG P s 0‖ := hge_m s ⟨hs_in.1.le, hs_in.2.le⟩
    have hmu : ‖MvPolynomial.eval (spherePtC s 0) (polyMu j P)‖ ≤ C * Real.sqrt (1 - s ^ 2) :=
      hC_bound s ⟨hs_in.1.le, hs_in.2.le⟩ 0
    have him_le : |spAlphaU j P s 0| ≤ ‖spGu j P s 0 / spG P s 0‖ := Complex.abs_im_le_norm _
    rw [Real.norm_eq_abs]
    refine him_le.trans ?_
    rw [norm_div]
    dsimp [spGu]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1s_pos]
    have hrt_sq : Real.sqrt (1 - s ^ 2) ^ 2 = 1 - s ^ 2 := Real.sq_sqrt h1s_pos.le
    have hgu_le : ‖MvPolynomial.eval (spherePtC s 0) (polyMu j P)‖ / (1 - s ^ 2) ≤
        C / Real.sqrt (1 - s ^ 2) := by
      rw [div_le_div_iff₀ h1s_pos hrt_pos]
      nlinarith [hmu, hrt_sq]
    calc (‖MvPolynomial.eval (spherePtC s 0) (polyMu j P)‖ / (1 - s ^ 2)) / ‖spG P s 0‖
        ≤ (C / Real.sqrt (1 - s ^ 2)) / m :=
          div_le_div₀ (by positivity) hgu_le hm_pos hgn
      _ = (C / m) * (1 / Real.sqrt (1 - s ^ 2)) := by ring
  rcases le_total 0 u with h0u | hu0
  · have hint_g : IntervalIntegrable (fun s ↦ (C / m) * (1 / Real.sqrt (1 - s ^ 2))) MeasureTheory.volume 0 u := by
      have hc : ContinuousOn (fun s ↦ (C / m) * (1 / Real.sqrt (1 - s ^ 2))) (Set.Icc 0 u) :=
        continuousOn_const.mul (continuousOn_const.div
          (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))).continuousOn
          fun s hs ↦ (Real.sqrt_pos.mpr (by nlinarith [hs.1, hs.2, hu.2])).ne')
      exact hc.intervalIntegrable_of_Icc h0u
    have hle := intervalIntegral.norm_integral_le_of_norm_le h0u
      (Filter.Eventually.of_forall fun s hs ↦ hle_pt s (by rwa [Set.uIoc_of_le h0u])) hint_g
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul,
      integral_inv_sqrt_one_sub_sq 0 u (by norm_num) h0u hu.2, Real.arcsin_zero, sub_zero] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left (Real.arcsin_le_pi_div_two u) (by positivity))
  · have hsymm : |∫ s in (0 : ℝ)..u, spAlphaU j P s 0| = |∫ s in u..0, spAlphaU j P s 0| := by
      rw [intervalIntegral.integral_symm, abs_neg]
    rw [hsymm]
    have hint_g : IntervalIntegrable (fun s ↦ (C / m) * (1 / Real.sqrt (1 - s ^ 2))) MeasureTheory.volume u 0 := by
      have hc : ContinuousOn (fun s ↦ (C / m) * (1 / Real.sqrt (1 - s ^ 2))) (Set.Icc u 0) :=
        continuousOn_const.mul (continuousOn_const.div
          (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))).continuousOn
          fun s hs ↦ (Real.sqrt_pos.mpr (by nlinarith [hs.1, hs.2, hu.1])).ne')
      exact hc.intervalIntegrable_of_Icc hu0
    have hle := intervalIntegral.norm_integral_le_of_norm_le hu0
      (Filter.Eventually.of_forall fun s hs ↦ hle_pt s (by rwa [Set.uIoc_of_ge hu0])) hint_g
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul,
      integral_inv_sqrt_one_sub_sq u 0 hu.1 hu0 (by norm_num), Real.arcsin_zero, zero_sub] at hle
    have hneg : -Real.arcsin u ≤ Real.pi / 2 := by linarith [Real.neg_pi_div_two_le_arcsin u]
    exact hle.trans (mul_le_mul_of_nonneg_left hneg (by positivity))

lemma exists_abs_bound_on_rect (f : ℝ × ℝ → ℝ)
    (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi))) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      |f (u, t)| ≤ M := by
  obtain ⟨p, _, hp⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    (s := Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi))
    ⟨(0, 0), ⟨by norm_num, by norm_num⟩, ⟨le_rfl, by positivity⟩⟩
    hf.abs
  exact ⟨|f p|, abs_nonneg _, fun u hu t ht ↦ hp ⟨hu, ht⟩⟩

private lemma sp_step4_phi_bound
    (P : MvPolynomial (Fin 3) ℂ)
    (hno : ∀ n0 : Sphere2, MvPolynomial.eval (fun i ↦ (n0.1 i : ℂ)) P ≠ 0) :
    ∃ M2 : ℝ, 0 ≤ M2 ∧ ∀ u ∈ Set.Ioo (-1 : ℝ) 1, ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      |∫ t in (0 : ℝ)..φ, spAlphaPhi P u t| ≤ M2 := by
  have hg_ne : ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ φ : ℝ, spG P u φ ≠ 0 := by
    intro u hu φ
    have hclamp : max (-1 : ℝ) (min 1 u) = u := by rw [min_eq_right hu.2, max_eq_right hu.1]
    have hpt : (fun i ↦ ((spherePtS2 u φ).1 i : ℂ)) = spherePtC u φ := by
      ext i; fin_cases i <;> simp [spherePtS2, spherePtVec, spherePtC, mkVec3, hclamp]
    have := hno (spherePtS2 u φ)
    rwa [hpt] at this
  have hg_cont : Continuous (fun p : ℝ × ℝ ↦ spG P p.1 p.2) :=
    (continuous_eval_spherePtC P).congr fun ⟨_, _⟩ ↦ rfl
  have hgφ_cont : Continuous (fun p : ℝ × ℝ ↦ spGφ P p.1 p.2) :=
    (continuous_eval_spherePtC (polyLPhi P)).congr fun ⟨_, _⟩ ↦ rfl
  have hαφ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ spAlphaPhi P p.1 p.2)
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
    Complex.continuous_im.comp_continuousOn
      (hgφ_cont.continuousOn.div hg_cont.continuousOn fun p hp ↦ hg_ne p.1 hp.1 p.2)
  obtain ⟨Mφ, hMφ_nn, hle_Mφ⟩ := exists_abs_bound_on_rect (fun p ↦ spAlphaPhi P p.1 p.2) hαφ_cont
  refine ⟨(2 * Real.pi) * Mφ, by positivity, fun u hu φ hφ ↦ ?_⟩
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := φ) (C := Mφ)
    (f := fun t ↦ spAlphaPhi P u t) (fun t ht ↦ by
      rw [Set.uIoc_of_le hφ.1] at ht
      rw [Real.norm_eq_abs]
      exact hle_Mφ u ⟨hu.1.le, hu.2.le⟩ t ⟨ht.1.le, ht.2.trans hφ.2⟩)
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hφ.1] at hle
  nlinarith [hφ.2]

private lemma sp_step4
    (j : ℕ) (P : MvPolynomial (Fin 3) ℂ) (hhom : P.IsHomogeneous j)
    (hno : ∀ n0 : Sphere2, MvPolynomial.eval (fun i ↦ (n0.1 i : ℂ)) P ≠ 0) :
    ∃ Mα : ℝ, 0 ≤ Mα ∧ ∀ u ∈ Set.Ioo (-1 : ℝ) 1, ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      |spAlpha j P u φ| ≤ Mα := by
  obtain ⟨M1, hM1, h1⟩ := sp_step4_u_bound j P hhom hno
  obtain ⟨M2, hM2, h2⟩ := sp_step4_phi_bound P hno
  exact ⟨M1 + M2, by linarith, fun u hu φ hφ ↦ (abs_add_le _ _).trans (add_le_add (h1 u hu) (h2 u hu φ hφ))⟩

lemma sp_step3_4
    (j : ℕ) (P : MvPolynomial (Fin 3) ℂ) (hhom : P.IsHomogeneous j)
    (hno : ∀ n0 : Sphere2, MvPolynomial.eval (fun i ↦ (n0.1 i : ℂ)) P ≠ 0)
    (hpolar : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, ∀ φ : ℝ,
        spG P u φ / (‖spG P u φ‖ : ℂ) =
          (spG P 0 0 / (‖spG P 0 0‖ : ℂ)) * Complex.exp (Complex.I * (spAlpha j P u φ : ℂ))) :
    (∀ u ∈ Set.Ioo (-1 : ℝ) 1, ∀ φ : ℝ,
        HasDerivAt (fun s ↦ spAlpha j P s φ) (spAlphaU j P u φ) u) ∧
    (∃ Mα : ℝ, 0 ≤ Mα ∧ ∀ u ∈ Set.Ioo (-1 : ℝ) 1, ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        |spAlpha j P u φ| ≤ Mα) :=
  ⟨sp_step3 j P hhom hno hpolar, sp_step4 j P hhom hno⟩


lemma exists_pos_lower_bound_on_rect (f : ℝ × ℝ → ℂ)
    (hf_cont : Continuous f)
    (hf_ne : ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), f (u, φ) ≠ 0) :
    ∃ m : ℝ, 0 < m ∧ ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), m ≤ ‖f (u, φ)‖ := by
  have hcomp : IsCompact (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
    isCompact_Icc.prod isCompact_Icc
  have hne : (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)).Nonempty :=
    ⟨(0, 0), ⟨by norm_num, by norm_num⟩, ⟨le_rfl, by positivity⟩⟩
  obtain ⟨pMin, hpMin_mem, hpMin⟩ := hcomp.exists_isMinOn hne hf_cont.norm.continuousOn
  refine ⟨‖f pMin‖, norm_pos_iff.mpr (hf_ne pMin.1 hpMin_mem.1 pMin.2 hpMin_mem.2), fun u hu φ hφ ↦ ?_⟩
  exact hpMin ⟨hu, hφ⟩

end Hudson
