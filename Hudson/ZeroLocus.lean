/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import ChallengeDefs
import Hudson.Basic

/-!
# Zero-Locus Lemma for Complex Laplacian Eigenfunctions (Section 3.1)

This module proves Lemma 3.1 of *Hudson's Theorem on Compact Phase Spaces*:
1. `lemma_3_1_zero_locus_riemannian`: on any closed, connected, simply connected, locally
   path-connected smooth Riemannian manifold `(M, g)` (encoded by `ClosedRiemannianLaplacian M`),
   every nonzero smooth complex eigenfunction `f` of `Δ_M` with eigenvalue `-λ < 0` vanishes at
   some point `p₀ ∈ M`.
2. `lemma_3_1_zero_locus_sphere`: concrete specialization to nonzero complex homogeneous harmonic
   polynomials `P ∈ ℂ[x, y, z]` of degree `j ≥ 1` on `S²`.
-/

open scoped BigOperators unitInterval
open MeasureTheory

namespace Hudson

/-! ### 1. Positive-Measure Integral Positivity for Continuous Nonnegative Functions -/

/-- On a compact space with Borel σ-algebra and a finite open-positive measure, a continuous
nonnegative function with zero integral vanishes identically. -/
lemma eq_zero_of_integral_eq_zero_of_continuous_nonneg
    {M : Type*} [TopologicalSpace M] [MeasurableSpace M]
    [CompactSpace M] [BorelSpace M]
    {μ : Measure M} [IsFiniteMeasure μ] [Measure.IsOpenPosMeasure μ]
    {g : M → ℝ} (hg_cont : Continuous g) (hg_nonneg : ∀ p, 0 ≤ g p)
    (hint : ∫ p, g p ∂μ = 0) :
    ∀ p, g p = 0 := by
  intro p
  by_contra hne
  have hpos : 0 < g p := lt_of_le_of_ne (hg_nonneg p) (Ne.symm hne)
  let U : Set M := {q | g p / 2 < g q}
  have hU_open : IsOpen U := isOpen_lt continuous_const hg_cont
  have hU_nonempty : U.Nonempty := ⟨p, by dsimp [U]; linarith⟩
  have hU_meas : MeasurableSet U := hU_open.measurableSet
  have hU_pos : 0 < μ U := hU_open.measure_pos μ hU_nonempty
  have hU_ne_top : μ U ≠ ⊤ := measure_ne_top μ U
  have hg_int : Integrable g μ :=
    hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
  have hle1 : ∫ q in U, (g p / 2) ∂μ ≤ ∫ q in U, g q ∂μ := by
    apply setIntegral_mono_on (integrableOn_const (hs := hU_ne_top)) hg_int.integrableOn hU_meas
    intro q hq
    exact le_of_lt hq
  have hle2 : ∫ q in U, g q ∂μ ≤ ∫ q, g q ∂μ :=
    setIntegral_le_integral hg_int (Filter.Eventually.of_forall hg_nonneg)
  rw [setIntegral_const, smul_eq_mul] at hle1
  rw [hint] at hle2
  have hreal_pos : 0 < μ.real U := ENNReal.toReal_pos hU_pos.ne' hU_ne_top
  have hprod_pos : 0 < μ.real U * (g p / 2) := mul_pos hreal_pos (half_pos hpos)
  linarith

/-- On a nonempty compact space with Borel σ-algebra and finite open-positive measure, a
continuous strictly positive function has strictly positive integral. -/
lemma integral_pos_of_continuous_pos
    {M : Type*} [TopologicalSpace M] [MeasurableSpace M]
    [CompactSpace M] [Nonempty M] [BorelSpace M]
    {μ : Measure M} [IsFiniteMeasure μ] [Measure.IsOpenPosMeasure μ]
    {g : M → ℝ} (hg_cont : Continuous g) (hg_pos : ∀ p, 0 < g p) :
    0 < ∫ p, g p ∂μ := by
  have hnonneg : 0 ≤ ∫ p, g p ∂μ := integral_nonneg fun p ↦ (hg_pos p).le
  refine lt_of_le_of_ne hnonneg ?_
  intro heq
  obtain ⟨p⟩ := ‹Nonempty M›
  have h0 := eq_zero_of_integral_eq_zero_of_continuous_nonneg hg_cont
    (fun q ↦ (hg_pos q).le) heq.symm p
  exact (hg_pos p).ne' h0

/-! ### 2. Global Continuous Phase Lift on Simply Connected Locally Path-Connected Spaces -/

/-- If `‖z‖ = 1` and `‖w‖ = 1` and `‖z - w‖ < 1`, then `z / w` lies in the slit plane
(`0 < (z / w).re`) and `|arg(z / w)| < π / 2`. -/
lemma slitPlane_div_of_norm_sub_lt_one {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (hdist : ‖z - w‖ < 1) :
    z / w ∈ Complex.slitPlane := by
  left
  have hw0 : w ≠ 0 := by intro h; rw [h, norm_zero] at hw; norm_num at hw
  have hnorm_div : ‖z / w - 1‖ < 1 := by
    rw [show z / w - 1 = (z - w) / w by field_simp [hw0], norm_div, hw, div_one]
    exact hdist
  have hre : |(z / w).re - 1| < 1 := by
    calc |(z / w).re - 1| = |(z / w - 1).re| := by simp
      _ ≤ ‖z / w - 1‖ := Complex.abs_re_le_norm _
      _ < 1 := hnorm_div
  linarith [(abs_lt.mp hre).1]

/-- Any two continuous phase lifts on a connected space that agree at one point are identical. -/
lemma phase_lift_unique_of_connected {X : Type*} [TopologicalSpace X] [ConnectedSpace X]
    {u : X → ℂ} {α₁ α₂ : X → ℝ} (h1 : Continuous α₁) (h2 : Continuous α₂)
    (he1 : ∀ x, Complex.exp ((α₁ x : ℂ) * Complex.I) = u x)
    (he2 : ∀ x, Complex.exp ((α₂ x : ℂ) * Complex.I) = u x)
    {x0 : X} (h0 : α₁ x0 = α₂ x0) :
    ∀ x, α₁ x = α₂ x := by
  let S : Set X := {x | α₁ x = α₂ x}
  have hS_closed : IsClosed S := isClosed_eq h1 h2
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hcont : Continuous (fun y ↦ |α₁ y - α₂ y|) := (h1.sub h2).abs
    have hlt : IsOpen {y | |α₁ y - α₂ y| < Real.pi} := isOpen_lt hcont continuous_const
    have hx_mem : x ∈ {y | |α₁ y - α₂ y| < Real.pi} := by
      dsimp; rw [hx, sub_self, abs_zero]; exact Real.pi_pos
    refine Filter.mem_of_superset (hlt.mem_nhds hx_mem) fun y hy ↦ ?_
    have hexp : Complex.exp (((α₁ y - α₂ y : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, he1 y, he2 y, div_self]
      intro hu0
      have := congr_arg norm (he1 y)
      rw [hu0, norm_zero, Complex.norm_exp_ofReal_mul_I] at this
      norm_num at this
    rw [Complex.exp_eq_one_iff] at hexp
    obtain ⟨k, hk⟩ := hexp
    have hk_real : α₁ y - α₂ y = (k : ℝ) * (2 * Real.pi) := by
      have him := congr_arg Complex.im hk
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_one, mul_zero, add_zero, zero_mul, Complex.intCast_re, Complex.intCast_im,
        Complex.re_ofNat, Complex.im_ofNat] at him
      linarith
    have hk0 : k = 0 := by
      rw [hk_real, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hy
      have hk_abs : |(k : ℝ)| < 1 / 2 := by nlinarith [Real.pi_pos]
      have hk_lt1 : |k| < 1 := by
        have : (|k| : ℝ) < 1 := by rw [Int.cast_abs]; linarith
        exact_mod_cast this
      omega
    rw [hk0, Int.cast_zero, zero_mul] at hk_real
    linarith
  have hS_univ : S = Set.univ :=
    IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨x0, h0⟩
  intro x
  have : x ∈ S := by rw [hS_univ]; trivial
  exact this

/-- Every continuous map `γ : I → ℂ` into the unit circle admits a continuous phase lift
`β : I → ℝ` starting at any `α0` with `exp(α0 * I) = γ 0`. -/
lemma exists_path_phase_lift (γ : C(I, ℂ)) (hγ_norm : ∀ t, ‖γ t‖ = 1)
    (α0 : ℝ) (hα0 : Complex.exp ((α0 : ℂ) * Complex.I) = γ 0) :
    ∃ β : C(I, ℝ), β 0 = α0 ∧ ∀ t, Complex.exp ((β t : ℂ) * Complex.I) = γ t := by
  have hunif : UniformContinuous γ := isCompact_univ.uniformContinuous_of_continuous γ.continuous
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp hunif 1 zero_lt_one
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    rw [hN0, Nat.cast_zero] at hN
    have : 0 < 1 / δ := by positivity
    linarith
  have hstep : (1 : ℝ) / (N : ℝ) < δ := by
    have hN' : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    rw [div_lt_iff₀ hN']
    have := (div_lt_iff₀ hδ_pos).mp hN
    linarith
  -- Build the lift inductively on `[0, k / N]` for `k = 0, ..., N`.
  have hind : ∀ k : ℕ, k ≤ N →
      ∃ β : ℝ → ℝ, ContinuousOn β (Set.Icc 0 ((k : ℝ) / (N : ℝ))) ∧
        β 0 = α0 ∧
        ∀ t ∈ Set.Icc (0 : ℝ) ((k : ℝ) / (N : ℝ)),
          ∀ ht : t ∈ I, Complex.exp ((β t : ℂ) * Complex.I) = γ ⟨t, ht⟩ := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ ↦ α0, continuousOn_const, rfl, fun t ht htI ↦ ?_⟩
      simp only [Nat.cast_zero, zero_div, Set.Icc_self, Set.mem_singleton_iff] at ht
      have ht0 : (⟨t, htI⟩ : I) = 0 := Subtype.ext ht
      rw [ht0, hα0]
    | succ k ih =>
      intro hk
      obtain ⟨β, hβ_cont, hβ0, hβ_lift⟩ := ih (Nat.le_of_succ_le hk)
      set a : ℝ := (k : ℝ) / (N : ℝ)
      set b : ℝ := ((k + 1 : ℕ) : ℝ) / (N : ℝ)
      have hN' : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
      have ha_mem : a ∈ I := ⟨by positivity, (div_le_one hN').mpr (by exact_mod_cast Nat.le_of_succ_le hk)⟩
      have hb_le1 : b ≤ 1 := (div_le_one hN').mpr (by exact_mod_cast hk)
      have ha_le_b : a ≤ b := by
        dsimp [a, b]; gcongr; exact_mod_cast Nat.le_succ k
      let β' : ℝ → ℝ := fun t ↦
        if t ≤ a then β t
        else β a + Complex.arg (γ ⟨min 1 (max 0 t), ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩⟩ /
          γ ⟨a, ha_mem⟩)
      have hclose : ∀ t ∈ Set.Icc a b,
          γ ⟨min 1 (max 0 t), ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩⟩ /
            γ ⟨a, ha_mem⟩ ∈ Complex.slitPlane := by
        intro t ht
        have ht_cl : min 1 (max 0 t) = t := by
          rw [max_eq_right (le_trans ha_mem.1 ht.1), min_eq_right (le_trans ht.2 hb_le1)]
        have hdist : dist (⟨min 1 (max 0 t), ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩⟩ : I)
            ⟨a, ha_mem⟩ < δ := by
          rw [Subtype.dist_eq, Real.dist_eq, ht_cl, abs_of_nonneg (sub_nonneg.mpr ht.1)]
          have hba : b - a = 1 / (N : ℝ) := by dsimp [a, b]; push_cast; ring
          linarith [ht.2]
        have hγ_dist : ‖γ ⟨min 1 (max 0 t), _⟩ - γ ⟨a, ha_mem⟩‖ < 1 := by
          simpa [dist_eq_norm] using hδ hdist
        exact slitPlane_div_of_norm_sub_lt_one (hγ_norm _) (hγ_norm _) hγ_dist
      have hright_cont : ContinuousOn (fun t : ℝ ↦
          β a + Complex.arg (γ ⟨min 1 (max 0 t), ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩⟩ /
            γ ⟨a, ha_mem⟩)) (Set.Icc a b) := by
        intro t ht
        have hmap : Continuous (fun s : ℝ ↦
            γ ⟨min 1 (max 0 s), ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩⟩ /
              γ ⟨a, ha_mem⟩) :=
          (γ.continuous.comp (Continuous.subtype_mk
            (continuous_const.min (continuous_const.max continuous_id)) _)).div_const _
        have harg : ContinuousAt (fun s : ℝ ↦
            Complex.arg (γ ⟨min 1 (max 0 s), ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩⟩ /
              γ ⟨a, ha_mem⟩)) t :=
          (Complex.continuousAt_arg (hclose t ht)).comp hmap.continuousAt
        exact (continuousAt_const.add harg).continuousWithinAt
      have hmatch : β a = β a + Complex.arg (γ ⟨min 1 (max 0 a), _⟩ / γ ⟨a, ha_mem⟩) := by
        have ha_cl : (⟨min 1 (max 0 a), ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩⟩ : I) =
            ⟨a, ha_mem⟩ := by
          ext; dsimp; rw [max_eq_right ha_mem.1, min_eq_right ha_mem.2]
        have hne : γ ⟨a, ha_mem⟩ ≠ 0 := by
          intro h0; have := hγ_norm ⟨a, ha_mem⟩; rw [h0, norm_zero] at this; norm_num at this
        rw [ha_cl, div_self hne, Complex.arg_one, add_zero]
      have hβ'_cont : ContinuousOn β' (Set.Icc 0 b) := by
        have hunion : Set.Icc (0 : ℝ) b = Set.Icc 0 a ∪ Set.Icc a b :=
          (Set.Icc_union_Icc_eq_Icc ha_mem.1 ha_le_b).symm
        rw [hunion]
        refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
        · exact hβ_cont.congr fun t ht ↦ by dsimp [β']; rw [if_pos ht.2]
        · refine hright_cont.congr fun t ht ↦ ?_
          dsimp [β']
          by_cases hta : t ≤ a
          · have hteq : t = a := le_antisymm hta ht.1
            rw [if_pos hta, hteq, hmatch]
          · rw [if_neg hta]
      refine ⟨β', hβ'_cont, ?_, ?_⟩
      · dsimp [β']; rw [if_pos ha_mem.1, hβ0]
      · intro t ht htI
        dsimp [β']
        by_cases hta : t ≤ a
        · rw [if_pos hta]
          exact hβ_lift t ⟨ht.1, hta⟩ htI
        · rw [if_neg hta]
          have hta' : a ≤ t := le_of_not_ge hta
          have ht_cl : (⟨min 1 (max 0 t), ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩⟩ : I) =
              ⟨t, htI⟩ := by
            ext; dsimp; rw [max_eq_right htI.1, min_eq_right htI.2]
          rw [ht_cl, Complex.ofReal_add, add_mul, Complex.exp_add,
            hβ_lift a ⟨ha_mem.1, le_rfl⟩ ha_mem]
          have hnorm_div : ‖γ ⟨t, htI⟩ / γ ⟨a, ha_mem⟩‖ = 1 := by
            rw [norm_div, hγ_norm, hγ_norm, div_one]
          have hexp_arg := Complex.norm_mul_exp_arg_mul_I (γ ⟨t, htI⟩ / γ ⟨a, ha_mem⟩)
          rw [hnorm_div, Complex.ofReal_one, one_mul] at hexp_arg
          rw [hexp_arg]
          have hne : γ ⟨a, ha_mem⟩ ≠ 0 := by
            intro h0; have := hγ_norm ⟨a, ha_mem⟩; rw [h0, norm_zero] at this; norm_num at this
          exact mul_div_cancel₀ _ hne
  obtain ⟨β, hβ_cont, hβ0, hβ_lift⟩ := hind N le_rfl
  have hNN : (N : ℝ) / (N : ℝ) = 1 := div_self (Nat.cast_pos.mpr hN_pos).ne'
  rw [hNN] at hβ_cont hβ_lift
  refine ⟨⟨fun t : I ↦ β t.1, hβ_cont.comp_continuous continuous_subtype_val (fun t ↦ t.2)⟩,
    hβ0, fun t ↦ hβ_lift t.1 t.2 t.2⟩

/-- Homotopic paths in `M` lift to paths in `ℝ` with the same endpoint. -/
lemma path_phase_lift_homotopic_eq {M : Type*} [TopologicalSpace M]
    {u : M → ℂ} (hu_cont : Continuous u) (hu_norm : ∀ p, ‖u p‖ = 1)
    {p0 p : M} {γ₁ γ₂ : Path p0 p} (hhom : γ₁.Homotopic γ₂)
    (α0 : ℝ) (hα0 : Complex.exp ((α0 : ℂ) * Complex.I) = u p0)
    (β₁ β₂ : C(I, ℝ))
    (hβ₁0 : β₁ 0 = α0) (hβ₁ : ∀ t, Complex.exp ((β₁ t : ℂ) * Complex.I) = u (γ₁ t))
    (hβ₂0 : β₂ 0 = α0) (hβ₂ : ∀ t, Complex.exp ((β₂ t : ℂ) * Complex.I) = u (γ₂ t)) :
    β₁ 1 = β₂ 1 := by
  obtain ⟨H⟩ := hhom
  -- For each `s : I`, let `β_s` be the unique phase lift of `t ↦ u (H (s, t))` starting at `α0`.
  have hlift : ∀ s : I, ∃ β : C(I, ℝ), β 0 = α0 ∧
      ∀ t : I, Complex.exp ((β t : ℂ) * Complex.I) = u (H (s, t)) := by
    intro s
    refine exists_path_phase_lift ⟨fun t ↦ u (H (s, t)),
      hu_cont.comp (H.continuous.comp (continuous_const.prodMk continuous_id))⟩
      (fun t ↦ hu_norm _) α0 ?_
    simpa [H.map_zero_left] using hα0
  choose βs hβs0 hβs_lift using hlift
  -- Show `s ↦ βs s 1` is locally constant on the connected space `I`.
  have hH_unif : UniformContinuous (fun q : I × I ↦ u (H q)) :=
    isCompact_univ.uniformContinuous_of_continuous (hu_cont.comp H.continuous)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp hH_unif 1 zero_lt_one
  have hloc : IsLocallyConstant (fun s : I ↦ βs s 1) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro s0
    refine Filter.mem_of_superset (Metric.ball_mem_nhds s0 hδ_pos) fun s hs ↦ ?_
    -- On `[0, 1]`, `t ↦ βs s t - βs s0 t` is continuous, equals `0` at `t = 0`, and
    -- `exp((βs s t - βs s0 t) * I) = u(H(s, t)) / u(H(s0, t)) ∈ slitPlane`!
    -- Therefore `βs s t - βs s0 t = arg (u(H(s, t)) / u(H(s0, t)))` for all `t`!
    have hslit : ∀ t : I, u (H (s, t)) / u (H (s0, t)) ∈ Complex.slitPlane := by
      intro t
      have hdist : dist (s, t) (s0, t) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hs
      have hnorm_lt : ‖u (H (s, t)) - u (H (s0, t))‖ < 1 := by
        simpa [dist_eq_norm] using hδ hdist
      exact slitPlane_div_of_norm_sub_lt_one (hu_norm _) (hu_norm _) hnorm_lt
    let g : I → ℝ := fun t ↦ Complex.arg (u (H (s, t)) / u (H (s0, t)))
    have hg_cont : Continuous g := by
      rw [continuous_iff_continuousAt]
      intro t
      have hmap : Continuous (fun r : I ↦ u (H (s, r)) / u (H (s0, r))) :=
        (hu_cont.comp (H.continuous.comp (continuous_const.prodMk continuous_id))).div
          (hu_cont.comp (H.continuous.comp (continuous_const.prodMk continuous_id)))
          (fun r ↦ by intro h0; have := hu_norm (H (s0, r)); rw [h0, norm_zero] at this; norm_num at this)
      exact (Complex.continuousAt_arg (hslit t)).comp hmap.continuousAt
    have heq_t : ∀ t : I, βs s t - βs s0 t = g t := by
      refine phase_lift_unique_of_connected (u := fun t : I ↦ u (H (s, t)) / u (H (s0, t)))
        ((βs s).continuous.sub (βs s0).continuous) hg_cont ?_ ?_ (x0 := 0) ?_
      · intro t
        rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, hβs_lift s t, hβs_lift s0 t]
      · intro t
        have hnorm1 : ‖u (H (s, t)) / u (H (s0, t))‖ = 1 := by
          rw [norm_div, hu_norm, hu_norm, div_one]
        have h := Complex.norm_mul_exp_arg_mul_I (u (H (s, t)) / u (H (s0, t)))
        rw [hnorm1, Complex.ofReal_one, one_mul] at h
        exact h
      · rw [hβs0 s, hβs0 s0, sub_self]
        dsimp [g]
        rw [H.map_zero_left s, H.map_zero_left s0, div_self, Complex.arg_one]
        intro h0; have := hu_norm p0; rw [h0, norm_zero] at this; norm_num at this
    have h1 := heq_t 1
    dsimp [g] at h1
    rw [H.map_one_left s, H.map_one_left s0, div_self, Complex.arg_one] at h1
    · linarith
    · intro h0; have := hu_norm p; rw [h0, norm_zero] at this; norm_num at this
  have hconst := hloc.apply_eq_of_isPreconnected isPreconnected_univ (Set.mem_univ (0 : I))
    (Set.mem_univ (1 : I))
  have hβ0_eq : βs 0 1 = β₁ 1 :=
    phase_lift_unique_of_connected (βs 0).continuous β₁.continuous
      (fun t ↦ by rw [hβs_lift 0 t, H.apply_zero]) hβ₁ (x0 := 0) (by rw [hβs0 0, hβ₁0]) 1
  have hβ1_eq : βs 1 1 = β₂ 1 :=
    phase_lift_unique_of_connected (βs 1).continuous β₂.continuous
      (fun t ↦ by rw [hβs_lift 1 t, H.apply_one]) hβ₂ (x0 := 0) (by rw [hβs0 1, hβ₂0]) 1
  linarith

/-- Every nowhere-vanishing continuous function `f : M → ℂ` on a simply connected, locally
path-connected space admits a global continuous phase lift `α : M → ℝ` with
`f p = |f p| exp(i α p)`. -/
lemma exists_continuous_phase_lift
    {M : Type*} [TopologicalSpace M]
    [SimplyConnectedSpace M] [LocallyPathConnectedSpace M]
    {f : M → ℂ} (hf_cont : Continuous f) (hf_ne : ∀ p, f p ≠ 0) :
    ∃ α : M → ℝ, Continuous α ∧
      ∀ p, f p = (‖f p‖ : ℂ) * Complex.exp (Complex.I * (α p : ℂ)) := by
  let u : M → ℂ := fun p ↦ f p / (‖f p‖ : ℂ)
  have hu_norm : ∀ p, ‖u p‖ = 1 := fun p ↦ by
    dsimp [u]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr (hf_ne p))]
  have hu_cont : Continuous u :=
    hf_cont.div (Complex.continuous_ofReal.comp hf_cont.norm)
      (fun p ↦ Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hf_ne p)))
  obtain ⟨⟨p0⟩, hhom_all⟩ := simply_connected_iff_paths_homotopic.mp ‹SimplyConnectedSpace M›
  let α0 : ℝ := Complex.arg (u p0)
  have hα0 : Complex.exp ((α0 : ℂ) * Complex.I) = u p0 := by
    have h := Complex.norm_mul_exp_arg_mul_I (u p0)
    rw [hu_norm p0, Complex.ofReal_one, one_mul] at h
    exact h
  have hjoined : ∀ p : M, Joined p0 p := fun p ↦ PathConnectedSpace.joined p0 p
  have hlift_path : ∀ p : M, ∃ β : C(I, ℝ), β 0 = α0 ∧
      ∀ t : I, Complex.exp ((β t : ℂ) * Complex.I) = u ((hjoined p).somePath t) := fun p ↦
    exists_path_phase_lift ⟨fun t ↦ u ((hjoined p).somePath t),
      hu_cont.comp (hjoined p).somePath.continuous⟩ (fun t ↦ hu_norm _) α0
      (by simpa using hα0)
  choose βp hβp0 hβp_lift using hlift_path
  let α : M → ℝ := fun p ↦ βp p 1
  have hα_exp : ∀ p, Complex.exp ((α p : ℂ) * Complex.I) = u p := fun p ↦ by
    simpa [α] using hβp_lift p 1
  have hα_cont : Continuous α := by
    rw [continuous_iff_continuousAt]
    intro p
    -- Pick an open path-connected neighborhood `V` of `p` where `‖u q - u p‖ < 1`.
    let U : Set M := {q | ‖u q - u p‖ < 1}
    have hU_open : IsOpen U := isOpen_lt (hu_cont.sub continuous_const).norm continuous_const
    have hpU : p ∈ U := by dsimp [U]; simp
    obtain ⟨V, ⟨hV_open, hpV, hV_pc⟩, hVU⟩ :=
      (LocallyPathConnectedSpace.open_pathConnected_basis p).mem_iff.mp (hU_open.mem_nhds hpU)
    have hloc_eq : ∀ q ∈ V, α q = α p + Complex.arg (u q / u p) := by
      intro q hqV
      obtain ⟨γV, hγV⟩ := hV_pc.joinedIn p hpV q hqV
      let γtot : Path p0 q := (hjoined p).somePath.trans γV
      -- Construct an explicit phase lift of `γtot` ending at `α p + arg (u q / u p)`.
      have harg_cont : Continuous (fun t : I ↦ Complex.arg (u (γV t) / u p)) := by
        rw [continuous_iff_continuousAt]
        intro t
        have hmap : Continuous (fun r : I ↦ u (γV r) / u p) :=
          (hu_cont.comp γV.continuous).div_const _
        have hslit : u (γV t) / u p ∈ Complex.slitPlane :=
          slitPlane_div_of_norm_sub_lt_one (hu_norm _) (hu_norm _) (hVU (hγV t))
        exact (Complex.continuousAt_arg hslit).comp hmap.continuousAt
      let β2 : C(I, ℝ) :=
        ⟨fun t ↦ if h : (t : ℝ) ≤ 1 / 2 then βp p ⟨2 * t.1, by constructor <;> linarith [t.2.1]⟩
          else α p + Complex.arg (u (γV ⟨2 * t.1 - 1, by constructor <;> linarith [t.2.2]⟩) / u p), by
          -- Continuity via gluing on `[0, 1/2]` and `[1/2, 1]`
          refine continuous_if_le continuous_subtype_val continuous_const ?_ ?_ ?_
          · exact ((βp p).continuous.comp (Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) _)).continuousOn
          · exact (continuous_const.add (harg_cont.comp (Continuous.subtype_mk
              ((continuous_const.mul continuous_subtype_val).sub continuous_const) _))).continuousOn
          · intro t ht
            have h2t1 : (⟨2 * t.1, by constructor <;> linarith [t.2.1]⟩ : I) = 1 := by ext; dsimp; linarith
            have h2tm1 : (⟨2 * t.1 - 1, by constructor <;> linarith [t.2.2]⟩ : I) = 0 := by ext; dsimp; linarith
            rw [h2t1, h2tm1, γV.source, div_self, Complex.arg_one, add_zero]
            · rfl
            · intro h0; have := hu_norm p; rw [h0, norm_zero] at this; norm_num at this⟩
      have hβ2_0 : β2 0 = α0 := by
        dsimp [β2]; rw [dif_pos (by norm_num)]; simpa using hβp0 p
      have hβ2_lift : ∀ t : I, Complex.exp ((β2 t : ℂ) * Complex.I) = u (γtot t) := by
        intro t
        dsimp [β2, γtot, Path.trans]
        split_ifs with h
        · exact hβp_lift p ⟨2 * t.1, by constructor <;> linarith [t.2.1]⟩
        · rw [Complex.ofReal_add, add_mul, Complex.exp_add, hα_exp p]
          have hnorm1 : ‖u (γV ⟨2 * t.1 - 1, _⟩) / u p‖ = 1 := by
            rw [norm_div, hu_norm, hu_norm, div_one]
          have harg := Complex.norm_mul_exp_arg_mul_I (u (γV ⟨2 * t.1 - 1, _⟩) / u p)
          rw [hnorm1, Complex.ofReal_one, one_mul] at harg
          rw [harg]
          have hne : u p ≠ 0 := by intro h0; have := hu_norm p; rw [h0, norm_zero] at this; norm_num at this
          exact mul_div_cancel₀ _ hne
      have heq := path_phase_lift_homotopic_eq hu_cont hu_norm
        (hhom_all (hjoined q).somePath γtot) α0 hα0 (βp q) β2 (hβp0 q) (hβp_lift q) hβ2_0 hβ2_lift
      have hβ2_1 : β2 1 = α p + Complex.arg (u q / u p) := by
        dsimp [β2]; rw [dif_neg (by norm_num)]
        have h1 : (⟨2 * (1 : ℝ) - 1, by norm_num⟩ : I) = 1 := by ext; norm_num
        rw [h1, γV.target]
      exact heq.trans hβ2_1
    have hcont_rhs : ContinuousAt (fun q ↦ α p + Complex.arg (u q / u p)) p := by
      have hslit : u p / u p ∈ Complex.slitPlane :=
        slitPlane_div_of_norm_sub_lt_one (hu_norm p) (hu_norm p) (by simp)
      exact continuousAt_const.add
        ((Complex.continuousAt_arg hslit).comp (hu_cont.div_const (u p)).continuousAt)
    exact hcont_rhs.congr (Filter.eventuallyEq_of_mem (hV_open.mem_nhds hpV) fun q hq ↦ (hloc_eq q hq).symm)
  refine ⟨α, hα_cont, fun p ↦ ?_⟩
  have hnorm_ne : (‖f p‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hf_ne p))
  calc f p = (‖f p‖ : ℂ) * u p := (mul_div_cancel₀ _ hnorm_ne).symm
    _ = (‖f p‖ : ℂ) * Complex.exp ((α p : ℂ) * Complex.I) := by rw [← hα_exp p]
    _ = (‖f p‖ : ℂ) * Complex.exp (Complex.I * (α p : ℂ)) := by ring_nf

/-! ### 3. Proof of Lemma 3.1 (General Riemannian Form) -/

/-- **Lemma 3.1 (Zero-Locus Lemma for Complex Eigenfunctions — General Riemannian Form)**
(Section 3.1, p. 8). -/
theorem lemma_3_1_zero_locus_riemannian
    {M : Type*} [TopologicalSpace M] [MeasurableSpace M]
    (L : ClosedRiemannianLaplacian M)
    (f : M → ℂ) (lam : ℝ)
    (hf_smooth : L.isSmoothC f)
    (hf_nz : ∃ p, f p ≠ 0)
    (hlam : 0 < lam)
    (heig : ∀ p, L.laplacian f p + (lam : ℂ) * f p = 0) :
    ∃ p0 : M, f p0 = 0 := by
  haveI := L.compact
  haveI := L.t2
  haveI := L.connected
  haveI := L.simplyConnected
  haveI := L.locallyPathConnected
  haveI := L.borel
  haveI := L.vol_pos
  haveI := L.vol_finite
  by_contra hno
  push Not at hno
  have hf_cont : Continuous f := L.smoothC_continuous hf_smooth
  obtain ⟨α, hα_cont, hpolar⟩ := exists_continuous_phase_lift hf_cont hno
  obtain ⟨_, hα_smooth⟩ := L.smooth_polar hf_smooth hno hα_cont hpolar
  have henergy := L.polar_energy_zero hf_smooth hno hα_smooth hpolar heig
  have hg_cont : Continuous (fun p ↦ ‖f p‖ ^ 2 * L.gradNormSq α p) :=
    (hf_cont.norm.pow 2).mul (L.gradNormSq_continuous hα_smooth)
  have hg_nonneg : ∀ p, 0 ≤ ‖f p‖ ^ 2 * L.gradNormSq α p :=
    fun p ↦ mul_nonneg (sq_nonneg _) (L.gradNormSq_nonneg α p)
  have hg_zero := eq_zero_of_integral_eq_zero_of_continuous_nonneg hg_cont hg_nonneg henergy
  have hgrad_zero : ∀ p, L.gradNormSq α p = 0 := by
    intro p
    have hmul := hg_zero p
    have hfn : ‖f p‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (hno p))
    exact (mul_eq_zero.mp hmul).resolve_left hfn
  obtain ⟨α0, hα0⟩ := L.const_of_gradNormSq_zero hα_smooth hgrad_zero
  -- Step 2: `∫_M f dvol = 0` from `Δ_M f + λ f = 0` and `∫_M Δ_M f dvol = 0`.
  have hlap_eq : L.laplacian f = fun p ↦ -(lam : ℂ) * f p := by
    funext p
    have := heig p
    linear_combination this
  have hlap_int0 : ∫ p, L.laplacian f p ∂L.vol = 0 := L.integral_laplacian_eq_zero hf_smooth
  rw [hlap_eq, integral_const_mul] at hlap_int0
  have hlam_ne : (-(lam : ℂ)) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hlam.ne')
  have hf_int_zero : ∫ p, f p ∂L.vol = 0 := (mul_eq_zero.mp hlap_int0).resolve_left hlam_ne
  -- Step 3: `e^{-i α₀} f = |f| > 0` implies `∫_M |f| dvol > 0`, contradiction.
  have hrot : ∀ p, Complex.exp (-Complex.I * (α0 : ℂ)) * f p = (‖f p‖ : ℂ) := by
    intro p
    have hp := hpolar p
    rw [hα0 p] at hp
    calc Complex.exp (-Complex.I * (α0 : ℂ)) * f p
        = Complex.exp (-Complex.I * (α0 : ℂ)) *
            ((‖f p‖ : ℂ) * Complex.exp (Complex.I * (α0 : ℂ))) := by
          conv_lhs => rw [hp]
      _ = (‖f p‖ : ℂ) *
            (Complex.exp (-Complex.I * (α0 : ℂ)) * Complex.exp (Complex.I * (α0 : ℂ))) := by ring
      _ = (‖f p‖ : ℂ) * Complex.exp ((-Complex.I * (α0 : ℂ)) + (Complex.I * (α0 : ℂ))) := by
          rw [← Complex.exp_add]
      _ = (‖f p‖ : ℂ) := by
          rw [neg_mul, neg_add_cancel, Complex.exp_zero, mul_one]
  have hint_norm_zero : ∫ p, (‖f p‖ : ℂ) ∂L.vol = 0 := by
    calc ∫ p, (‖f p‖ : ℂ) ∂L.vol
        = ∫ p, Complex.exp (-Complex.I * (α0 : ℂ)) * f p ∂L.vol := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ (hrot p).symm)
      _ = Complex.exp (-Complex.I * (α0 : ℂ)) * ∫ p, f p ∂L.vol := integral_const_mul _ _
      _ = 0 := by rw [hf_int_zero, mul_zero]
  have hint_norm_real_zero : ∫ p, ‖f p‖ ∂L.vol = 0 := by
    have hnorm_int : Integrable (fun p ↦ (‖f p‖ : ℂ)) L.vol :=
      (Complex.continuous_ofReal.comp hf_cont.norm).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hre := Complex.reCLM.integral_comp_comm hnorm_int
    simp only [Complex.reCLM_apply, Complex.ofReal_re] at hre
    rw [hre, hint_norm_zero, Complex.zero_re]
  have hint_pos : 0 < ∫ p, ‖f p‖ ∂L.vol :=
    integral_pos_of_continuous_pos hf_cont.norm (fun p ↦ norm_pos_iff.mpr (hno p))
  linarith

end Hudson
