/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import ChallengeDefs
import Hudson.Basic
import Hudson.RotHelpers
import Hudson.CompactLie
import Hudson.HarmonicBounds
import Hudson.PiRotation
import Hudson.SphereIntegral
import Hudson.PiRotationOrthog

/-!
# The Spherical Hudson Theorem (Theorem 1.1, Section 4)

This module proves Theorem 1.1 of *Hudson's Theorem on Compact Phase Spaces*:
for every spin `j ∈ (1/2)ℕ` (`twoJ = 2j > 0`), every `SU(2)`-covariant self-dual
Stratonovich–Weyl kernel `Δ`, and every unit vector `|ψ⟩ ∈ ℋ_j`,
`∃ n ∈ S², W_ψ(n) < 0`.
-/

open scoped Matrix ComplexConjugate BigOperators Polynomial

namespace Hudson

/-! ### 1. Positivity of `sphereMuIntegral` on Continuous Nonnegative Functions -/

/-- A continuous nonnegative function on `S²` with `sphereMuIntegral twoJ F = 0` vanishes
identically on `S²`. -/
lemma eq_zero_of_sphereMuIntegral_eq_zero {twoJ : ℕ} {F : Sphere2 → ℝ}
    (hF_cont : Continuous F) (hF_nonneg : ∀ n, 0 ≤ F n)
    (hint : sphereMuIntegral twoJ F = 0) :
    ∀ n : Sphere2, F n = 0 := by
  have hpos_pref : 0 < ((twoJ : ℝ) + 1) * (1 / (4 * Real.pi)) := by positivity
  have hI0 : ∫ u in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), F (spherePtS2 u φ) = 0 := by
    unfold sphereMuIntegral sphereNormIntegral at hint
    nlinarith
  have hpt_cont : Continuous (fun p : ℝ × ℝ ↦ F (spherePtS2 p.1 p.2)) := by
    refine hF_cont.comp (Continuous.subtype_mk ?_ _)
    unfold spherePtVec mkVec3
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact (Real.continuous_sqrt.comp (continuous_const.sub
        (((continuous_const.max (continuous_const.min continuous_fst)).pow 2)))).mul
        (Real.continuous_cos.comp continuous_snd)
    · exact (Real.continuous_sqrt.comp (continuous_const.sub
        (((continuous_const.max (continuous_const.min continuous_fst)).pow 2)))).mul
        (Real.continuous_sin.comp continuous_snd)
    · exact continuous_const.max (continuous_const.min continuous_fst)
  have hall_uφ : ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      F (spherePtS2 u φ) = 0 := by
    intro u hu φ hφ
    by_contra hne
    have hpos : 0 < F (spherePtS2 u φ) := lt_of_le_of_ne (hF_nonneg _) (Ne.symm hne)
    have hopen : IsOpen {p : ℝ × ℝ | F (spherePtS2 u φ) / 2 < F (spherePtS2 p.1 p.2)} :=
      isOpen_lt continuous_const hpt_cont
    have hmem : (u, φ) ∈ {p : ℝ × ℝ | F (spherePtS2 u φ) / 2 < F (spherePtS2 p.1 p.2)} := by
      dsimp; linarith
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen (u, φ) hmem
    let u1 := max (-1 : ℝ) (u - δ / 4)
    let u2 := min (1 : ℝ) (u + δ / 4)
    let φ1 := max (0 : ℝ) (φ - δ / 4)
    let φ2 := min (2 * Real.pi) (φ + δ / 4)
    have hu_lt : u1 < u2 := by
      dsimp [u1, u2]
      refine max_lt (lt_min (by norm_num) (by linarith [hu.1])) (lt_min (by linarith [hu.2]) (by linarith))
    have hφ_lt : φ1 < φ2 := by
      dsimp [φ1, φ2]
      have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
      refine max_lt (lt_min h2pi (by linarith [hφ.1])) (lt_min (by linarith [hφ.2]) (by linarith))
    have hbox_gt : ∀ u' ∈ Set.Icc u1 u2, ∀ φ' ∈ Set.Icc φ1 φ2,
        F (spherePtS2 u φ) / 2 < F (spherePtS2 u' φ') := by
      intro u' hu' φ' hφ'
      have hmem' : (u', φ') ∈ Metric.ball (u, φ) δ := by
        rw [Metric.mem_ball, Prod.dist_eq]
        have hdu : |u' - u| ≤ δ / 4 := abs_le.mpr
          ⟨by dsimp [u1] at hu'; linarith [le_max_right (-1 : ℝ) (u - δ / 4)],
           by dsimp [u2] at hu'; linarith [min_le_right (1 : ℝ) (u + δ / 4)]⟩
        have hdφ : |φ' - φ| ≤ δ / 4 := abs_le.mpr
          ⟨by dsimp [φ1] at hφ'; linarith [le_max_right (0 : ℝ) (φ - δ / 4)],
           by dsimp [φ2] at hφ'; linarith [min_le_right (2 * Real.pi) (φ + δ / 4)]⟩
        rw [Real.dist_eq, Real.dist_eq]
        exact max_lt (by linarith) (by linarith)
      exact hball hmem'
    have hinner_ge : ∀ u' ∈ Set.Icc u1 u2,
        (φ2 - φ1) * (F (spherePtS2 u φ) / 2) ≤
          ∫ φ' in (0 : ℝ)..(2 * Real.pi), F (spherePtS2 u' φ') := by
      intro u' hu'
      have hc : Continuous (fun φ' ↦ F (spherePtS2 u' φ')) :=
        hpt_cont.comp (continuous_const.prodMk continuous_id)
      have h1 : ∫ φ' in φ1..φ2, F (spherePtS2 u' φ') ≤
          ∫ φ' in (0 : ℝ)..(2 * Real.pi), F (spherePtS2 u' φ') := by
        have h0le : 0 ≤ φ1 := le_max_left _ _
        have hle2pi : φ2 ≤ 2 * Real.pi := min_le_left _ _
        have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
          (hc.intervalIntegrable 0 φ1) (hc.intervalIntegrable φ1 (2 * Real.pi))
        have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
          (hc.intervalIntegrable φ1 φ2) (hc.intervalIntegrable φ2 (2 * Real.pi))
        have ha : 0 ≤ ∫ φ' in (0 : ℝ)..φ1, F (spherePtS2 u' φ') :=
          intervalIntegral.integral_nonneg h0le fun _ _ ↦ hF_nonneg _
        have hb : 0 ≤ ∫ φ' in φ2..(2 * Real.pi), F (spherePtS2 u' φ') :=
          intervalIntegral.integral_nonneg hle2pi fun _ _ ↦ hF_nonneg _
        linarith
      have h2 : (φ2 - φ1) * (F (spherePtS2 u φ) / 2) ≤
          ∫ φ' in φ1..φ2, F (spherePtS2 u' φ') := by
        have hconst := intervalIntegral.integral_const (a := φ1) (b := φ2) (F (spherePtS2 u φ) / 2)
        rw [smul_eq_mul] at hconst
        rw [← hconst]
        exact intervalIntegral.integral_mono_on hφ_lt.le
          (continuous_const.intervalIntegrable (μ := MeasureTheory.volume) _ _)
          (hc.intervalIntegrable (μ := MeasureTheory.volume) _ _)
          fun φ' hφ' ↦ (hbox_gt u' hu' φ' hφ').le
      linarith
    have houter_cont : Continuous (fun u' ↦ ∫ φ' in (0 : ℝ)..(2 * Real.pi), F (spherePtS2 u' φ')) :=
      continuous_intervalIntegral_of_continuous (by positivity : (0 : ℝ) ≤ 2 * Real.pi) hpt_cont
    have houter_nonneg : ∀ u' : ℝ, 0 ≤ ∫ φ' in (0 : ℝ)..(2 * Real.pi), F (spherePtS2 u' φ') :=
      fun u' ↦ intervalIntegral.integral_nonneg (by positivity) fun _ _ ↦ hF_nonneg _
    have h3 : (u2 - u1) * ((φ2 - φ1) * (F (spherePtS2 u φ) / 2)) ≤
        ∫ u' in (-1 : ℝ)..1, ∫ φ' in (0 : ℝ)..(2 * Real.pi), F (spherePtS2 u' φ') := by
      have hm1le : -1 ≤ u1 := le_max_left _ _
      have hle1 : u2 ≤ 1 := min_le_left _ _
      have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
        (houter_cont.intervalIntegrable (-1) u1) (houter_cont.intervalIntegrable u1 1)
      have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
        (houter_cont.intervalIntegrable u1 u2) (houter_cont.intervalIntegrable u2 1)
      have ha : 0 ≤ ∫ u' in (-1 : ℝ)..u1, ∫ φ' in (0 : ℝ)..(2 * Real.pi), F (spherePtS2 u' φ') :=
        intervalIntegral.integral_nonneg hm1le fun u' _ ↦ houter_nonneg u'
      have hb : 0 ≤ ∫ u' in u2..1, ∫ φ' in (0 : ℝ)..(2 * Real.pi), F (spherePtS2 u' φ') :=
        intervalIntegral.integral_nonneg hle1 fun u' _ ↦ houter_nonneg u'
      have hc : (u2 - u1) * ((φ2 - φ1) * (F (spherePtS2 u φ) / 2)) ≤
          ∫ u' in u1..u2, ∫ φ' in (0 : ℝ)..(2 * Real.pi), F (spherePtS2 u' φ') := by
        have hconst := intervalIntegral.integral_const (a := u1) (b := u2)
          ((φ2 - φ1) * (F (spherePtS2 u φ) / 2))
        rw [smul_eq_mul] at hconst
        rw [← hconst]
        exact intervalIntegral.integral_mono_on hu_lt.le
          (continuous_const.intervalIntegrable (μ := MeasureTheory.volume) _ _)
          (houter_cont.intervalIntegrable (μ := MeasureTheory.volume) _ _)
          fun u' hu' ↦ hinner_ge u' hu'
      linarith
    have hprod_pos : 0 < (u2 - u1) * ((φ2 - φ1) * (F (spherePtS2 u φ) / 2)) :=
      mul_pos (sub_pos.mpr hu_lt) (mul_pos (sub_pos.mpr hφ_lt) (half_pos hpos))
    linarith
  intro n
  have hn : n.1 0 ^ 2 + n.1 1 ^ 2 + n.1 2 ^ 2 = 1 := by
    have := norm_sq_vec3 n.1; rw [n.2, one_pow] at this; exact this.symm
  have hu_mem : n.1 2 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
  set r := Real.sqrt (1 - n.1 2 ^ 2)
  by_cases hr0 : r = 0
  · have h0 : n.1 0 = 0 := by
      have : 1 - n.1 2 ^ 2 = 0 := by
        have hnonneg : 0 ≤ 1 - n.1 2 ^ 2 := by nlinarith
        nlinarith [Real.sq_sqrt hnonneg]
      nlinarith
    have h1 : n.1 1 = 0 := by
      have : 1 - n.1 2 ^ 2 = 0 := by
        have hnonneg : 0 ≤ 1 - n.1 2 ^ 2 := by nlinarith
        nlinarith [Real.sq_sqrt hnonneg]
      nlinarith
    have heq : spherePtS2 (n.1 2) 0 = n := by
      ext i
      have hclamp : max (-1 : ℝ) (min 1 (n.1 2)) = n.1 2 := by
        rw [min_eq_right hu_mem.2, max_eq_right hu_mem.1]
      fin_cases i
      · change Real.sqrt (1 - max (-1 : ℝ) (min 1 (n.1 2)) ^ 2) * Real.cos 0 = n.1 0
        rw [hclamp]; simp [r, hr0, h0]
      · change Real.sqrt (1 - max (-1 : ℝ) (min 1 (n.1 2)) ^ 2) * Real.sin 0 = n.1 1
        rw [hclamp]; simp [r, hr0, h1]
      · change max (-1 : ℝ) (min 1 (n.1 2)) = n.1 2
        exact hclamp
    rw [← heq]
    exact hall_uφ (n.1 2) hu_mem 0 ⟨le_rfl, by positivity⟩
  · have hr_pos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr0)
    set z : ℂ := ⟨n.1 0 / r, n.1 1 / r⟩
    have hz_norm : ‖z‖ = 1 := by
      have hsq : ‖z‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        dsimp [z]
        have hr2 : r ^ 2 = 1 - n.1 2 ^ 2 := Real.sq_sqrt (by nlinarith)
        field_simp [hr_pos.ne']
        nlinarith
      nlinarith [norm_nonneg z]
    set φ0 := if 0 ≤ Complex.arg z then Complex.arg z else Complex.arg z + 2 * Real.pi
    have hφ0_mem : φ0 ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
      dsimp [φ0]
      split_ifs with h
      · exact ⟨h, (Complex.arg_le_pi z).trans (by linarith [Real.pi_pos])⟩
      · push Not at h
        exact ⟨by linarith [Complex.neg_pi_lt_arg z], by linarith⟩
    have hcosφ : Real.cos φ0 = n.1 0 / r := by
      have hc : Real.cos (Complex.arg z) = n.1 0 / r := by
        have := Complex.cos_arg (show z ≠ 0 by intro h0; rw [h0, norm_zero] at hz_norm; norm_num at hz_norm)
        simpa [hz_norm, z] using this
      dsimp [φ0]; split_ifs <;> simp [Real.cos_add_two_pi, hc]
    have hsinφ : Real.sin φ0 = n.1 1 / r := by
      have hs : Real.sin (Complex.arg z) = n.1 1 / r := by
        have := Complex.sin_arg z
        simpa [hz_norm, z] using this
      dsimp [φ0]; split_ifs <;> simp [Real.sin_add_two_pi, hs]
    have heq : spherePtS2 (n.1 2) φ0 = n := by
      ext i
      have hclamp : max (-1 : ℝ) (min 1 (n.1 2)) = n.1 2 := by
        rw [min_eq_right hu_mem.2, max_eq_right hu_mem.1]
      fin_cases i
      · change Real.sqrt (1 - max (-1 : ℝ) (min 1 (n.1 2)) ^ 2) * Real.cos φ0 = n.1 0
        rw [hclamp, hcosφ]; exact mul_div_cancel₀ _ hr_pos.ne'
      · change Real.sqrt (1 - max (-1 : ℝ) (min 1 (n.1 2)) ^ 2) * Real.sin φ0 = n.1 1
        rw [hclamp, hsinφ]; exact mul_div_cancel₀ _ hr_pos.ne'
      · change max (-1 : ℝ) (min 1 (n.1 2)) = n.1 2
        exact hclamp
    rw [← heq]
    exact hall_uφ (n.1 2) hu_mem φ0 hφ0_mem

/-! ### 2. Great-Circle Restriction of Spherical Polynomials & Identity Theorem on `S²` -/

lemma isTrigPoly_zero (N : ℕ) : IsTrigPoly N (fun _ ↦ (0 : ℂ)) :=
  ⟨fun _ ↦ 0, fun _ ↦ by simp⟩

lemma isTrigPoly_const (N : ℕ) (a0 : ℂ) : IsTrigPoly N (fun _ ↦ a0) := by
  refine ⟨fun m ↦ if m = 0 then a0 else 0, fun t ↦ ?_⟩
  rw [Finset.sum_eq_single (0 : ℤ)]
  · simp
  · intro m _ hm; simp [hm]
  · intro h; exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) h

lemma isTrigPoly_add {N : ℕ} {f g : ℝ → ℂ} (hf : IsTrigPoly N f) (hg : IsTrigPoly N g) :
    IsTrigPoly N (fun t ↦ f t + g t) := by
  rcases hf with ⟨cf, hcf⟩
  rcases hg with ⟨cg, hcg⟩
  refine ⟨fun m ↦ cf m + cg m, fun t ↦ ?_⟩
  dsimp only
  rw [hcf t, hcg t, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ by ring

lemma isTrigPoly_mul {N1 N2 : ℕ} {f g : ℝ → ℂ} (hf : IsTrigPoly N1 f) (hg : IsTrigPoly N2 g) :
    IsTrigPoly (N1 + N2) (fun t ↦ f t * g t) := by
  rcases hf with ⟨cf, hcf⟩
  rcases hg with ⟨cg, hcg⟩
  let c : ℤ → ℂ := fun m ↦
    ∑ k ∈ Finset.Icc (-(N1 : ℤ)) (N1 : ℤ),
      if m - k ∈ Finset.Icc (-(N2 : ℤ)) (N2 : ℤ) then cf k * cg (m - k) else 0
  refine ⟨c, fun t ↦ ?_⟩
  dsimp only
  rw [hcf t, hcg t, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  trans ∑ k ∈ Finset.Icc (-(N1 : ℤ)) (N1 : ℤ), ∑ l ∈ Finset.Icc (-(N2 : ℤ)) (N2 : ℤ),
      (cf k * cg l) * Complex.exp (Complex.I * ((k + l : ℤ) : ℂ) * (t : ℂ))
  · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [show Complex.I * ((k + l : ℤ) : ℂ) * (t : ℂ) =
        Complex.I * (k : ℂ) * (t : ℂ) + Complex.I * (l : ℂ) * (t : ℂ) by push_cast; ring,
      Complex.exp_add]
    ring
  · simp only [c, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    symm
    rw [← Finset.sum_filter]
    have hfilt : (Finset.Icc (-((N1 + N2 : ℕ) : ℤ)) ((N1 + N2 : ℕ) : ℤ)).filter
        (fun m ↦ m - k ∈ Finset.Icc (-(N2 : ℤ)) (N2 : ℤ)) =
        (Finset.Icc (-(N2 : ℤ)) (N2 : ℤ)).map ⟨fun l ↦ k + l, fun _ _ h ↦ by omega⟩ := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨_, h2⟩; exact ⟨m - k, h2, by omega⟩
      · rintro ⟨l, hl, rfl⟩; refine ⟨⟨by omega, by omega⟩, by omega, by omega⟩
    rw [hfilt, Finset.sum_map]
    refine Finset.sum_congr rfl fun l hl ↦ by
      simp only [Function.Embedding.coeFn_mk, add_sub_cancel_left, hl, ↓reduceIte]

lemma isTrigPoly_mono {N1 N2 : ℕ} {f : ℝ → ℂ} (hle : N1 ≤ N2) (hf : IsTrigPoly N1 f) :
    IsTrigPoly N2 f := by
  rcases hf with ⟨cf, hcf⟩
  refine ⟨fun m ↦ if m ∈ Finset.Icc (-(N1 : ℤ)) (N1 : ℤ) then cf m else 0, fun t ↦ ?_⟩
  dsimp only
  rw [hcf t]
  symm
  simp only [ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  have hfilt : (Finset.Icc (-(N2 : ℤ)) (N2 : ℤ)).filter
      (fun m ↦ m ∈ Finset.Icc (-(N1 : ℤ)) (N1 : ℤ)) = Finset.Icc (-(N1 : ℤ)) (N1 : ℤ) := by
    ext m; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  rw [hfilt]

lemma isTrigPoly_pow {N : ℕ} {f : ℝ → ℂ} (hf : IsTrigPoly N f) (k : ℕ) :
    IsTrigPoly (k * N) (fun t ↦ f t ^ k) := by
  induction k with
  | zero => simpa using isTrigPoly_const 0 1
  | succ n ih =>
    have hmul := isTrigPoly_mul ih hf
    have hdeg : n * N + N = (n + 1) * N := by ring
    rw [hdeg] at hmul
    simpa [pow_succ] using hmul

/-- Every restriction of `P ∈ ℂ[x, y, z]` of total degree `≤ M` to a great circle
`γ(t) = cos t • a + sin t • u` is a trigonometric polynomial of degree at most `M`. -/
lemma isTrigPoly_eval_greatCircle {M : ℕ} (P : MvPolynomial (Fin 3) ℂ)
    (hdeg : P.totalDegree ≤ M) (a u : Vec3) :
    IsTrigPoly M (fun t : ℝ ↦
      MvPolynomial.eval (fun i ↦ ((Real.cos t • a + Real.sin t • u) i : ℂ)) P) := by
  have h1 : ∀ i : Fin 3, IsTrigPoly 1
      (fun t : ℝ ↦ ((Real.cos t • a + Real.sin t • u) i : ℂ)) := by
    intro i
    let c : ℤ → ℂ := fun m ↦
      if m = 1 then ((a i : ℂ) - Complex.I * (u i : ℂ)) / 2
      else if m = -1 then ((a i : ℂ) + Complex.I * (u i : ℂ)) / 2
      else 0
    refine ⟨c, fun t ↦ ?_⟩
    dsimp only
    have hIcc : Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ) = {-1, 0, 1} := by decide
    rw [hIcc]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      c, show (-1 : ℤ) ≠ 1 by decide, show (0 : ℤ) ≠ 1 by decide, show (0 : ℤ) ≠ -1 by decide,
      ↓reduceIte, zero_mul, add_zero]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul]
    rw [Complex.ofReal_cos, Complex.ofReal_sin, Complex.cos, Complex.sin]
    have h1' : Complex.exp (Complex.I * (-1 : ℤ) * (t : ℂ)) = Complex.exp (-(t : ℂ) * Complex.I) := by
      congr 1; push_cast; ring
    have h2' : Complex.exp (Complex.I * (1 : ℤ) * (t : ℂ)) = Complex.exp ((t : ℂ) * Complex.I) := by
      congr 1; push_cast; ring
    rw [h1', h2']
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    field_simp [Complex.I_ne_zero]
    linear_combination ((u i : ℂ) * (Complex.exp ((t : ℂ) * Complex.I) -
      Complex.exp (-(t : ℂ) * Complex.I))) * hI2
  have hmon : ∀ (d : Fin 3 →₀ ℕ) (c0 : ℂ), d.sum (fun _ e ↦ e) ≤ M →
      IsTrigPoly M (fun t : ℝ ↦
        MvPolynomial.eval (fun i ↦ ((Real.cos t • a + Real.sin t • u) i : ℂ))
          (MvPolynomial.monomial d c0)) := by
    intro d c0 hd
    have heval : ∀ t : ℝ,
        MvPolynomial.eval (fun i ↦ ((Real.cos t • a + Real.sin t • u) i : ℂ))
          (MvPolynomial.monomial d c0) =
        c0 * (((Real.cos t • a + Real.sin t • u) 0 : ℂ) ^ (d 0) *
              ((Real.cos t • a + Real.sin t • u) 1 : ℂ) ^ (d 1) *
              ((Real.cos t • a + Real.sin t • u) 2 : ℂ) ^ (d 2)) := by
      intro t
      rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Fin.prod_univ_three]
    simp_rw [heval]
    have hp0 := isTrigPoly_pow (h1 0) (d 0)
    have hp1 := isTrigPoly_pow (h1 1) (d 1)
    have hp2 := isTrigPoly_pow (h1 2) (d 2)
    have hp01 := isTrigPoly_mul hp0 hp1
    have hp012 := isTrigPoly_mul hp01 hp2
    have htot := isTrigPoly_mul (isTrigPoly_const 0 c0) hp012
    refine isTrigPoly_mono ?_ htot
    have hsum : d.sum (fun _ e ↦ e) = d 0 + d 1 + d 2 := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three]
    omega
  have hP_eq : P = ∑ d ∈ P.support, MvPolynomial.monomial d (P.coeff d) := P.as_sum
  have hsum_deg : ∀ s : Finset (Fin 3 →₀ ℕ),
      (∀ d ∈ s, d.sum (fun _ e ↦ e) ≤ M) →
      IsTrigPoly M (fun t : ℝ ↦
        ∑ d ∈ s, MvPolynomial.eval (fun i ↦ ((Real.cos t • a + Real.sin t • u) i : ℂ))
          (MvPolynomial.monomial d (P.coeff d))) := by
    intro s hs
    classical
    induction s using Finset.induction_on with
    | empty => simpa using isTrigPoly_zero M
    | insert d s hd_not ih =>
      simp_rw [Finset.sum_insert hd_not]
      refine isTrigPoly_add (hmon d _ (hs d (Finset.mem_insert_self d s))) ?_
      exact ih fun d' hd' ↦ hs d' (Finset.mem_insert_of_mem hd')
  have hfin := hsum_deg P.support fun d hd ↦
    (MvPolynomial.le_totalDegree hd).trans hdeg
  convert hfin using 1
  funext t
  conv_lhs => rw [hP_eq]
  rw [map_sum]

/-- A trigonometric polynomial vanishing on a nonempty open interval `(-ε, ε)` vanishes identically. -/
lemma isTrigPoly_eq_zero_of_vanish_Ioo {N : ℕ} {q : ℝ → ℂ} (hq : IsTrigPoly N q)
    {ε : ℝ} (hε : 0 < ε) (hvan : ∀ t ∈ Set.Ioo (-ε) ε, q t = 0) :
    ∀ t : ℝ, q t = 0 := by
  obtain ⟨c, hc⟩ := hq
  let R : ℂ[X] := trigToPoly N c
  have hnorm : ∀ t : ℝ, ‖q t‖ = ‖R.eval (Complex.exp (Complex.I * (t : ℂ)))‖ := fun t ↦ by
    rw [hc t, norm_trigToPoly_eval_eq]
  have hR_zero : R = 0 := by
    by_contra hR_ne
    let m : ℕ := R.roots.card + 1
    let δ : ℝ := min ε 1
    have hδ : 0 < δ := lt_min hε zero_lt_one
    let f : Fin m → ℂ := fun k ↦
      Complex.exp (Complex.I * ((((k.val + 1 : ℕ) : ℝ) * δ / ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ))
    have hf_inj : Function.Injective f := by
      intro k1 k2 h
      set t1 : ℝ := ((k1.val + 1 : ℕ) : ℝ) * δ / ((m + 1 : ℕ) : ℝ)
      set t2 : ℝ := ((k2.val + 1 : ℕ) : ℝ) * δ / ((m + 1 : ℕ) : ℝ)
      have ht1_pos : 0 < t1 := by positivity
      have ht2_pos : 0 < t2 := by positivity
      have ht1_lt : t1 < 1 := by
        have h1 : ((k1.val + 1 : ℕ) : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (show k1.val + 1 < m + 1 by omega)
        have hδ1 : δ ≤ 1 := min_le_right _ _
        have hmpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        rw [div_lt_one hmpos]
        nlinarith
      have ht2_lt : t2 < 1 := by
        have h1 : ((k2.val + 1 : ℕ) : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (show k2.val + 1 < m + 1 by omega)
        have hδ1 : δ ≤ 1 := min_le_right _ _
        have hmpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        rw [div_lt_one hmpos]
        nlinarith
      have harg : Real.sin t1 = Real.sin t2 := by
        have him := congr_arg Complex.im h
        simp only [f, show ∀ t : ℝ, Complex.I * (t : ℂ) = (t : ℂ) * Complex.I by intro t; ring,
          Complex.exp_ofReal_mul_I_im] at him
        exact him
      have ht_eq : t1 = t2 := by
        have hpi2 : (1 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
        exact Real.strictMonoOn_sin.injOn
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ harg
      have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hδ_ne : δ ≠ 0 := hδ.ne'
      have hval : ((k1.val + 1 : ℕ) : ℝ) = ((k2.val + 1 : ℕ) : ℝ) := by
        dsimp [t1, t2] at ht_eq
        field_simp [hm_ne, hδ_ne] at ht_eq
        exact ht_eq
      have hnat : k1.val + 1 = k2.val + 1 := by exact_mod_cast hval
      exact Fin.ext (by omega)
    have hf_root : ∀ k : Fin m, f k ∈ R.roots.toFinset := by
      intro k
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hR_ne]
      set t : ℝ := ((k.val + 1 : ℕ) : ℝ) * δ / ((m + 1 : ℕ) : ℝ)
      have ht_mem : t ∈ Set.Ioo (-ε) ε := by
        have ht_pos : 0 < t := by positivity
        have h1 : ((k.val + 1 : ℕ) : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (show k.val + 1 < m + 1 by omega)
        have hδε : δ ≤ ε := min_le_left _ _
        have hmpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have ht_lt : t < ε := by
          have : t < δ := by
            dsimp [t]; rw [div_lt_iff₀ hmpos]; nlinarith
          exact lt_of_lt_of_le this hδε
        exact ⟨by linarith, ht_lt⟩
      have hqt := hvan t ht_mem
      have hn0 := hnorm t
      rw [hqt, norm_zero] at hn0
      exact norm_eq_zero.mp hn0.symm
    have hcard : m ≤ R.roots.toFinset.card := by
      have := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin m))) f
        (fun k _ ↦ hf_root k) (fun k1 _ k2 _ h ↦ hf_inj h)
      simpa using this
    have hle := Multiset.toFinset_card_le R.roots
    omega
  intro t
  have hn := hnorm t
  rw [hR_zero, Polynomial.eval_zero, norm_zero] at hn
  exact norm_eq_zero.mp hn

/-- Polynomial identity theorem on `S²`: a spherical polynomial vanishing on a nonempty open
subset of `S²` vanishes identically on `S²`. -/
lemma isSphericalPoly_eq_zero_of_vanish_open {M : ℕ} {F : Sphere2 → ℂ}
    (hF : IsSphericalPoly M F) {U : Set Sphere2}
    (hU_open : IsOpen U) (hU_nonempty : U.Nonempty)
    (hvan : ∀ n ∈ U, F n = 0) :
    ∀ n : Sphere2, F n = 0 := by
  obtain ⟨P, hdeg, hP⟩ := hF
  obtain ⟨n1, hn1⟩ := hU_nonempty
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hU_open n1 hn1
  intro n2
  have hex : ∃ (u : Sphere2) (t2 : ℝ), dot3 n1.1 u.1 = 0 ∧
      n2.1 = Real.cos t2 • n1.1 + Real.sin t2 • u.1 := by
    let c : ℝ := dot3 n2.1 n1.1
    let w : Vec3 := n2.1 - c • n1.1
    have hn1_sq : dot3 n1.1 n1.1 = 1 := by
      have := norm_sq_vec3 n1.1; rw [n1.2, one_pow] at this; unfold dot3; linarith
    have hn2_sq : dot3 n2.1 n2.1 = 1 := by
      have := norm_sq_vec3 n2.1; rw [n2.2, one_pow] at this; unfold dot3; linarith
    have hw_orth : dot3 n1.1 w = 0 := by
      have hc_eq : c = n2.1 0 * n1.1 0 + n2.1 1 * n1.1 1 + n2.1 2 * n1.1 2 := rfl
      unfold w dot3 at *
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination -c * hn1_sq - hc_eq
    have hw_sq : ‖w‖ ^ 2 = 1 - c ^ 2 := by
      rw [norm_sq_vec3]; unfold w c dot3 at *
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      nlinarith
    by_cases hw0 : ‖w‖ = 0
    · obtain ⟨b, θ, hbz⟩ := exists_rodrigues_ez_eq n1
      let u : Sphere2 := ⟨rodriguesVec b θ exS2.1, norm_rodriguesVec b θ exS2⟩
      have hu_orth : dot3 n1.1 u.1 = 0 := by
        rw [← hbz, rodriguesVec_dot3]; unfold dot3 ezS2 exS2 mkVec3; norm_num
      have hw_zero : w = 0 := norm_eq_zero.mp hw0
      have hc2 : c ^ 2 = 1 := by nlinarith
      rcases sq_eq_one_iff.mp hc2 with hc1 | hcm1
      · refine ⟨u, 0, hu_orth, ?_⟩
        simp only [Real.cos_zero, one_smul, Real.sin_zero, zero_smul, add_zero]
        have : n2.1 - n1.1 = 0 := by simpa [w, hc1] using hw_zero
        exact sub_eq_zero.mp this
      · refine ⟨u, Real.pi, hu_orth, ?_⟩
        simp only [Real.cos_pi, Real.sin_pi, zero_smul, add_zero, neg_one_smul]
        have : n2.1 + n1.1 = 0 := by simpa [w, hcm1] using hw_zero
        exact eq_neg_of_add_eq_zero_left this
    · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
      let u : Sphere2 := ⟨‖w‖⁻¹ • w, by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hw_pos, inv_mul_cancel₀ hw_pos.ne']⟩
      have hu_orth : dot3 n1.1 u.1 = 0 := by
        unfold u dot3 at *
        simp only [PiLp.smul_apply, smul_eq_mul]
        linear_combination ‖w‖⁻¹ * hw_orth
      have hc_le : c ≤ 1 := by nlinarith [sq_nonneg ‖w‖]
      have hc_ge : -1 ≤ c := by nlinarith [sq_nonneg ‖w‖]
      refine ⟨u, Real.arccos c, hu_orth, ?_⟩
      rw [Real.cos_arccos hc_ge hc_le, Real.sin_arccos]
      have hsqrt : Real.sqrt (1 - c ^ 2) = ‖w‖ := by
        rw [← hw_sq, Real.sqrt_sq hw_pos.le]
      rw [hsqrt]
      ext i
      simp only [u, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hne : ‖w‖ ≠ 0 := hw_pos.ne'
      have hw_i : w i = n2.1 i - c * n1.1 i := by
        simp [w, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      rw [hw_i]
      field_simp [hne]
      ring
  obtain ⟨u, t2, hu_orth, hn2_eq⟩ := hex
  have hγ_norm : ∀ t : ℝ, ‖Real.cos t • n1.1 + Real.sin t • u.1‖ = 1 := by
    intro t
    have hn1_sq : dot3 n1.1 n1.1 = 1 := by
      have := norm_sq_vec3 n1.1; rw [n1.2, one_pow] at this; unfold dot3; linarith
    have hu_sq : dot3 u.1 u.1 = 1 := by
      have := norm_sq_vec3 u.1; rw [u.2, one_pow] at this; unfold dot3; linarith
    have hsc := Real.cos_sq_add_sin_sq t
    have hsq : ‖Real.cos t • n1.1 + Real.sin t • u.1‖ ^ 2 = 1 := by
      rw [norm_sq_vec3]; unfold dot3 at *
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination Real.cos t ^ 2 * hn1_sq + Real.sin t ^ 2 * hu_sq +
        2 * Real.cos t * Real.sin t * hu_orth + hsc
    nlinarith [norm_nonneg (Real.cos t • n1.1 + Real.sin t • u.1)]
  let q : ℝ → ℂ := fun t ↦
    MvPolynomial.eval (fun i ↦ ((Real.cos t • n1.1 + Real.sin t • u.1) i : ℂ)) P
  have hq_trig : IsTrigPoly M q := isTrigPoly_eval_greatCircle P hdeg n1.1 u.1
  let ε : ℝ := min (δ / 2) 1
  have hε : 0 < ε := lt_min (half_pos hδ_pos) zero_lt_one
  have hvan_q : ∀ t ∈ Set.Ioo (-ε) ε, q t = 0 := by
    intro t ht
    let pt : Sphere2 := ⟨Real.cos t • n1.1 + Real.sin t • u.1, hγ_norm t⟩
    have hpt_mem : pt ∈ U := by
      apply hball
      rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]
      have hdist_sq : ‖pt.1 - n1.1‖ ^ 2 = 2 * (1 - Real.cos t) := by
        have hn1_sq : dot3 n1.1 n1.1 = 1 := by
          have := norm_sq_vec3 n1.1; rw [n1.2, one_pow] at this; unfold dot3; linarith
        have hu_sq : dot3 u.1 u.1 = 1 := by
          have := norm_sq_vec3 u.1; rw [u.2, one_pow] at this; unfold dot3; linarith
        have hsc := Real.cos_sq_add_sin_sq t
        rw [norm_sq_vec3]; unfold pt dot3 at *
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        linear_combination (Real.cos t - 1) ^ 2 * hn1_sq + Real.sin t ^ 2 * hu_sq +
          2 * (Real.cos t - 1) * Real.sin t * hu_orth + hsc
      have hcos_lb : 1 - t ^ 2 / 2 ≤ Real.cos t := Real.one_sub_sq_div_two_le_cos (x := t)
      have habs : |t| < δ / 2 := abs_lt.mpr
        ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) ht.1,
         lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
      have ht2 : t ^ 2 < (δ / 2) ^ 2 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg t]
      have hlt : ‖pt.1 - n1.1‖ ^ 2 < δ ^ 2 := by nlinarith [hδ_pos]
      nlinarith [norm_nonneg (pt.1 - n1.1)]
    have := hvan pt hpt_mem
    rw [hP pt] at this
    exact this
  have hq0 := isTrigPoly_eq_zero_of_vanish_Ioo hq_trig hε hvan_q t2
  rw [hP n2]
  simpa [q, hn2_eq] using hq0

/-! ### 3. Proof of Theorem 1.1 (Spherical Hudson Theorem) -/

lemma wignerFn_rankOneProj_eq_expectVal {twoJ : ℕ} (Δ : Sphere2 → SpinOp twoJ)
    (ψ : SpinHilbert twoJ) (n : Sphere2) :
    wignerFn Δ (rankOneProj ψ) n = expectVal (Δ n) ψ := by
  unfold wignerFn rankOneProj expectVal Matrix.trace Matrix.diag
  simp only [Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring

lemma expectVal_hermitian_eq_re {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (ψ : EuclideanSpace ℂ (Fin d)) :
    expectVal A ψ = ((expectVal A ψ).re : ℂ) := by
  have hstar : star (expectVal A ψ) = expectVal A ψ := by
    unfold expectVal
    rw [star_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [star_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [star_mul', star_star]
    have hrc : star (A r c) = A c r := by
      have := congr_fun (congr_fun hA c) r
      simpa [Matrix.conjTranspose_apply] using this
    rw [hrc]; ring
  apply Complex.ext
  · simp
  · have := congr_arg Complex.im hstar
    simp only [Complex.star_def, Complex.conj_im] at this
    simp only [Complex.ofReal_im]
    linarith

lemma wignerFn_rankOneProj_continuous {twoJ : ℕ} {Δ : Sphere2 → SpinOp twoJ}
    (hΔ : IsSphericalSWKernel twoJ Δ) (ψ : SpinHilbert twoJ) :
    Continuous (wignerPureReal Δ ψ) := by
  obtain ⟨P, _, hP⟩ := hΔ.poly_deg (rankOneProj ψ)
  have hcontP : ∀ Q : MvPolynomial (Fin 3) ℂ,
      Continuous (fun n : Sphere2 ↦ MvPolynomial.eval (fun i ↦ (n.1 i : ℂ)) Q) := by
    have hcoord : Continuous (fun n : Sphere2 ↦ (fun i : Fin 3 ↦ (n.1 i : ℂ))) :=
      continuous_pi fun i ↦ Complex.continuous_ofReal.comp
        ((EuclideanSpace.proj i).continuous.comp continuous_subtype_val)
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a => simpa using continuous_const
    | add p q ihp ihq => simpa using ihp.add ihq
    | mul_X p k ihp => simpa using ihp.mul ((continuous_apply k).comp hcoord)
  have hcontC : Continuous (fun n : Sphere2 ↦ wignerFn Δ (rankOneProj ψ) n) := by
    have heq : (fun n : Sphere2 ↦ wignerFn Δ (rankOneProj ψ) n) =
        fun n : Sphere2 ↦ MvPolynomial.eval (fun i ↦ (n.1 i : ℂ)) P := funext hP
    rw [heq]; exact hcontP P
  have hre : wignerPureReal Δ ψ = fun n ↦ (wignerFn Δ (rankOneProj ψ) n).re := by
    funext n; unfold wignerPureReal; rw [wignerFn_rankOneProj_eq_expectVal]
  rw [hre]
  exact Complex.continuous_re.comp hcontC

lemma sphereMuIntegralC_ofReal (twoJ : ℕ) (F : Sphere2 → ℝ) (hF : Continuous F) :
    sphereMuIntegralC twoJ (fun n ↦ (F n : ℂ)) = (sphereMuIntegral twoJ F : ℂ) := by
  unfold sphereMuIntegralC sphereMuIntegral sphereNormIntegral
  have hpt : Continuous (fun p : ℝ × ℝ ↦ F (spherePtS2 p.1 p.2)) := by
    refine hF.comp (Continuous.subtype_mk ?_ _)
    unfold spherePtVec mkVec3
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact (Real.continuous_sqrt.comp (continuous_const.sub
        (((continuous_const.max (continuous_const.min continuous_fst)).pow 2)))).mul
        (Real.continuous_cos.comp continuous_snd)
    · exact (Real.continuous_sqrt.comp (continuous_const.sub
        (((continuous_const.max (continuous_const.min continuous_fst)).pow 2)))).mul
        (Real.continuous_sin.comp continuous_snd)
    · exact continuous_const.max (continuous_const.min continuous_fst)
  have hinner : ∀ u : ℝ,
      ∫ φ in (0 : ℝ)..(2 * Real.pi), (F (spherePtS2 u φ) : ℂ) =
        ((∫ φ in (0 : ℝ)..(2 * Real.pi), F (spherePtS2 u φ) : ℝ) : ℂ) := fun u ↦ by
    have hcomm := Complex.ofRealCLM.intervalIntegral_comp_comm
      ((hpt.comp (continuous_const.prodMk continuous_id)).intervalIntegrable
        (μ := MeasureTheory.volume) 0 (2 * Real.pi))
    simp only [Complex.ofRealCLM_apply] at hcomm
    exact hcomm
  simp_rw [hinner]
  have houter_cont : Continuous (fun u ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi), F (spherePtS2 u φ)) :=
    continuous_intervalIntegral_of_continuous (by positivity : (0 : ℝ) ≤ 2 * Real.pi) hpt
  have hcomm2 := Complex.ofRealCLM.intervalIntegral_comp_comm
    (houter_cont.intervalIntegrable (μ := MeasureTheory.volume) (-1) 1)
  simp only [Complex.ofRealCLM_apply] at hcomm2
  rw [hcomm2]
  push_cast; ring

/-- **Theorem 1.1 (Spherical Hudson Theorem)** (Section 1, p. 2 & Section 4, p. 12):
For every `j ∈ (1/2)ℕ` (`twoJ = 2j > 0`), every `SU(2)`-covariant self-dual
Stratonovich–Weyl kernel `Δ`, and every unit vector `|ψ⟩ ∈ ℋ_j`, `∃ n ∈ S², W_ψ(n) < 0`. -/
theorem theorem_1_1_spherical_hudson
    (twoJ : ℕ) (htwoJ : 0 < twoJ)
    (Δ : Sphere2 → SpinOp twoJ) (hΔ : IsSphericalSWKernel twoJ Δ)
    (ψ : SpinHilbert twoJ) (hψ : ‖ψ‖ = 1) :
    ∃ n : Sphere2, wignerPureReal Δ ψ n < 0 := by
  by_contra hno
  push Not at hno
  obtain ⟨a0, ha0⟩ := proposition_3_3_universal_pi_rotation_orthogonality twoJ htwoJ ψ hψ
  let U : SpinOp twoJ := spinPiRot twoJ a0
  let φ : SpinHilbert twoJ := WithLp.toLp 2 (fun r ↦ ∑ c, U r c * ψ c)
  have hPφ_eq : rankOneProj φ = U * rankOneProj ψ * Uᴴ := by
    ext r c
    simp only [rankOneProj, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, φ]
    simp only [Finset.sum_mul, Finset.mul_sum, star_sum, star_mul']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have htr0 : (rankOneProj ψ * rankOneProj φ).trace = 0 := by
    unfold Matrix.trace Matrix.diag
    have hfactor : ∀ r, (rankOneProj ψ * rankOneProj φ) r r =
        (ψ r * star (φ r)) * (∑ c, star (ψ c) * φ c) := fun r ↦ by
      simp only [Matrix.mul_apply, rankOneProj, Matrix.of_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ by ring
    simp_rw [hfactor]
    rw [← Finset.sum_mul]
    have hinner0 : ∑ c, star (ψ c) * φ c = 0 := by
      have heq : ∑ c, star (ψ c) * φ c = expectVal U ψ := by
        unfold expectVal φ
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ by ring
      rw [heq]; exact ha0
    rw [hinner0, mul_zero]
  let O : Sphere2 → Sphere2 := rodriguesS2 a0 (-Real.pi)
  have hWφ_eq : ∀ n : Sphere2, wignerFn Δ (rankOneProj φ) n = wignerFn Δ (rankOneProj ψ) (O n) := by
    intro n
    unfold wignerFn
    rw [hPφ_eq]
    have hcov := hΔ.covariant a0 (-Real.pi) n
    have hrot_neg : spinRot twoJ a0.1 (-Real.pi) = Uᴴ :=
      spinRot_neg_eq_conjTranspose twoJ a0.1 Real.pi
    have hrot_pos : (spinRot twoJ a0.1 (-Real.pi))ᴴ = U := by
      rw [hrot_neg, Matrix.conjTranspose_conjTranspose]
    rw [hrot_neg, hrot_pos] at hcov
    calc (U * rankOneProj ψ * Uᴴ * Δ n).trace
        = (rankOneProj ψ * (Uᴴ * Δ n * U)).trace := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_cycle]
          simp [Matrix.mul_assoc]
      _ = (rankOneProj ψ * Δ (O n)).trace := by rw [hcov]
  have hW_real : ∀ n : Sphere2, wignerFn Δ (rankOneProj ψ) n = (wignerPureReal Δ ψ n : ℂ) := by
    intro n
    rw [wignerFn_rankOneProj_eq_expectVal]
    exact expectVal_hermitian_eq_re (hΔ.hermitian n) ψ
  have htracial := hΔ.tracial (rankOneProj ψ) (rankOneProj φ)
  rw [htr0] at htracial
  have hprod_eq : (fun n ↦ wignerFn Δ (rankOneProj ψ) n * wignerFn Δ (rankOneProj φ) n) =
      fun n ↦ ((wignerPureReal Δ ψ n * wignerPureReal Δ ψ (O n) : ℝ) : ℂ) := by
    funext n
    rw [hWφ_eq n, hW_real n, hW_real (O n), Complex.ofReal_mul]
  rw [hprod_eq] at htracial
  have hcont_W : Continuous (wignerPureReal Δ ψ) := wignerFn_rankOneProj_continuous hΔ ψ
  have hcont_O : Continuous O := by
    refine Continuous.subtype_mk ?_ _
    unfold rodriguesVec cross3 dot3 mkVec3
    refine ((continuous_const.smul continuous_subtype_val).add
      (continuous_const.smul ((EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp
        (continuous_pi fun i ↦ ?_)))).add
      (((continuous_const.mul ?_)).smul continuous_const)
    · fin_cases i
      · exact (continuous_const.mul ((EuclideanSpace.proj 2).continuous.comp continuous_subtype_val)).sub
          (continuous_const.mul ((EuclideanSpace.proj 1).continuous.comp continuous_subtype_val))
      · exact (continuous_const.mul ((EuclideanSpace.proj 0).continuous.comp continuous_subtype_val)).sub
          (continuous_const.mul ((EuclideanSpace.proj 2).continuous.comp continuous_subtype_val))
      · exact (continuous_const.mul ((EuclideanSpace.proj 1).continuous.comp continuous_subtype_val)).sub
          (continuous_const.mul ((EuclideanSpace.proj 0).continuous.comp continuous_subtype_val))
    · exact ((continuous_const.mul ((EuclideanSpace.proj 0).continuous.comp continuous_subtype_val)).add
        (continuous_const.mul ((EuclideanSpace.proj 1).continuous.comp continuous_subtype_val))).add
        (continuous_const.mul ((EuclideanSpace.proj 2).continuous.comp continuous_subtype_val))
  rw [sphereMuIntegralC_ofReal twoJ _ (hcont_W.mul (hcont_W.comp hcont_O))] at htracial
  have hint0 : sphereMuIntegral twoJ (fun n ↦ wignerPureReal Δ ψ n * wignerPureReal Δ ψ (O n)) = 0 :=
    Complex.ofReal_eq_zero.mp htracial
  have hprod0 := eq_zero_of_sphereMuIntegral_eq_zero (hcont_W.mul (hcont_W.comp hcont_O))
    (fun n ↦ mul_nonneg (hno n) (hno (O n))) hint0
  have hW_all_zero : ∀ n : Sphere2, wignerFn Δ (rankOneProj ψ) n = 0 := by
    by_cases hex : ∃ n0 : Sphere2, wignerPureReal Δ ψ n0 ≠ 0
    · obtain ⟨n0, hn0⟩ := hex
      let Oinv : Sphere2 → Sphere2 := rodriguesS2 a0 Real.pi
      have hO_Oinv : ∀ n : Sphere2, O (Oinv n) = n := fun n ↦ by
        ext i; dsimp [O, Oinv, rodriguesS2]
        have := rodriguesVec_add a0 (-Real.pi) Real.pi n.1
        rw [neg_add_cancel, rodriguesVec_zero] at this
        exact congr_fun (congr_arg WithLp.ofLp this) i
      have hcont_Oinv : Continuous Oinv := by
        refine Continuous.subtype_mk ?_ _
        unfold rodriguesVec cross3 dot3 mkVec3
        refine ((continuous_const.smul continuous_subtype_val).add
          (continuous_const.smul ((EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp
            (continuous_pi fun i ↦ ?_)))).add
          (((continuous_const.mul ?_)).smul continuous_const)
        · fin_cases i
          · exact (continuous_const.mul ((EuclideanSpace.proj 2).continuous.comp continuous_subtype_val)).sub
              (continuous_const.mul ((EuclideanSpace.proj 1).continuous.comp continuous_subtype_val))
          · exact (continuous_const.mul ((EuclideanSpace.proj 0).continuous.comp continuous_subtype_val)).sub
              (continuous_const.mul ((EuclideanSpace.proj 2).continuous.comp continuous_subtype_val))
          · exact (continuous_const.mul ((EuclideanSpace.proj 1).continuous.comp continuous_subtype_val)).sub
              (continuous_const.mul ((EuclideanSpace.proj 0).continuous.comp continuous_subtype_val))
        · exact ((continuous_const.mul ((EuclideanSpace.proj 0).continuous.comp continuous_subtype_val)).add
            (continuous_const.mul ((EuclideanSpace.proj 1).continuous.comp continuous_subtype_val))).add
            (continuous_const.mul ((EuclideanSpace.proj 2).continuous.comp continuous_subtype_val))
      let V : Set Sphere2 := {n : Sphere2 | wignerPureReal Δ ψ (Oinv n) ≠ 0}
      have hV_open : IsOpen V := isOpen_ne.preimage (hcont_W.comp hcont_Oinv)
      have hV_ne : V.Nonempty := ⟨O n0, by
        show wignerPureReal Δ ψ (Oinv (O n0)) ≠ 0
        have hOO : Oinv (O n0) = n0 := by
          ext i; dsimp [O, Oinv, rodriguesS2]
          have := rodriguesVec_add a0 Real.pi (-Real.pi) n0.1
          rw [add_neg_cancel, rodriguesVec_zero] at this
          exact congr_fun (congr_arg WithLp.ofLp this) i
        rw [hOO]; exact hn0⟩
      have hvanV : ∀ n ∈ V, wignerFn Δ (rankOneProj ψ) n = 0 := by
        intro n hn
        have hp := hprod0 (Oinv n)
        rw [hO_Oinv n] at hp
        have h0 : wignerPureReal Δ ψ n = 0 := (mul_eq_zero.mp hp).resolve_left hn
        rw [hW_real n, h0, Complex.ofReal_zero]
      exact isSphericalPoly_eq_zero_of_vanish_open (hΔ.poly_deg (rankOneProj ψ)) hV_open hV_ne hvanV
    · push Not at hex
      intro n; rw [hW_real n, hex n, Complex.ofReal_zero]
  have htr1 := hΔ.tracial (rankOneProj ψ) (rankOneProj ψ)
  have hzero_int : sphereMuIntegralC twoJ
      (fun n ↦ wignerFn Δ (rankOneProj ψ) n * wignerFn Δ (rankOneProj ψ) n) = 0 := by
    simp_rw [hW_all_zero, mul_zero]
    unfold sphereMuIntegralC
    simp
  rw [hzero_int] at htr1
  have htr_self : (rankOneProj ψ * rankOneProj ψ).trace = 1 := by
    have hnorm_sq : ∑ c : Fin (twoJ + 1), star (ψ c) * ψ c = 1 := by
      have hsq : ‖ψ‖ ^ 2 = 1 := by rw [hψ, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hsq
      have hre : (∑ c : Fin (twoJ + 1), star (ψ c) * ψ c) =
          ((∑ c : Fin (twoJ + 1), ‖ψ c‖ ^ 2 : ℝ) : ℂ) := by
        push_cast
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hre, hsq, Complex.ofReal_one]
    unfold Matrix.trace Matrix.diag
    have hfac : ∀ r, (rankOneProj ψ * rankOneProj ψ) r r =
        (ψ r * star (ψ r)) * (∑ c, star (ψ c) * ψ c) := fun r ↦ by
      simp only [Matrix.mul_apply, rankOneProj, Matrix.of_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ by ring
    simp_rw [hfac, hnorm_sq, mul_one]
    have hcomm : ∑ r : Fin (twoJ + 1), ψ r * star (ψ r) = ∑ r : Fin (twoJ + 1), star (ψ r) * ψ r :=
      Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
    rw [hcomm, hnorm_sq]
  rw [htr_self] at htr1
  exact zero_ne_one htr1

end Hudson
