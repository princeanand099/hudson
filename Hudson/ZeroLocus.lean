/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import ChallengeDefs

/-!
# The Zero-Locus Theorem for Laplacian Eigenfunctions (Lemma 3.1, Section 3.1)

This module proves Lemma 3.1 of *Hudson's Theorem on Compact Phase Spaces*:
1. `polar_conservation_law` (Eq. 3.1): `r² Δ_M α + g(∇_M(r²), ∇_M α) = 0` from the polar
   product rule.
2. `polar_energy_eq_zero`: `∫_M r² |∇_M α|² dvol = 0` from Eq. (3.1), the gradient Leibniz rule,
   and Green's divergence theorem.
3. `lemma_3_1_zero_locus_riemannian`: on a closed, connected, simply connected, locally
   path-connected Riemannian manifold `(M, g)` (modeled via `ClosedRiemannianLaplacian M`),
   every non-identically-zero smooth complex eigenfunction `f : M → ℂ` with `Δ_M f + λ f = 0`
   (`λ > 0`) vanishes at some point `p₀ ∈ M`.
-/

open scoped BigOperators unitInterval
open MeasureTheory

namespace Hudson

/-! ### 1. Positivity of Integrals of Continuous Nonnegative Functions -/

/-- If `g : M → ℝ` is continuous and nonnegative on a compact topological space equipped with
a finite Borel measure that is positive on nonempty open sets, and `∫ g dμ = 0`, then `g ≡ 0`. -/
lemma eq_zero_of_integral_eq_zero_of_continuous_nonneg
    {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    {μ : Measure M} [IsFiniteMeasure μ] [Measure.IsOpenPosMeasure μ]
    {g : M → ℝ} (hg_cont : Continuous g) (hg_nonneg : ∀ p, 0 ≤ g p)
    (hint : ∫ p, g p ∂μ = 0) :
    ∀ p, g p = 0 := by
  intro p
  by_contra hne
  have hpos : 0 < g p := lt_of_le_of_ne (hg_nonneg p) (Ne.symm hne)
  let U : Set M := {q | g p / 2 < g q}
  have hU_open : IsOpen U := isOpen_lt continuous_const hg_cont
  have hpU : p ∈ U := by dsimp [U]; linarith
  have hU_nonempty : U.Nonempty := ⟨p, hpU⟩
  have hU_meas : MeasurableSet U := hU_open.measurableSet
  have hU_pos : 0 < μ U := hU_open.measure_pos μ hU_nonempty
  have hU_ne_top : μ U ≠ ⊤ := measure_ne_top μ U
  have hg_int : Integrable g μ :=
    hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
  have hle1 : ∫ q in U, (g p / 2) ∂μ ≤ ∫ q in U, g q ∂μ := by
    apply setIntegral_mono_on (integrableOn_const hU_ne_top) hg_int.integrableOn hU_meas
    intro q hq
    exact le_of_lt hq
  have hle2 : ∫ q in U, g q ∂μ ≤ ∫ q, g q ∂μ :=
    setIntegral_le_integral hg_int (Filter.Eventually.of_forall hg_nonneg)
  rw [setIntegral_const, smul_eq_mul] at hle1
  rw [hint] at hle2
  have hreal_pos : 0 < μ.real U := ENNReal.toReal_pos hU_pos.ne' hU_ne_top
  have hprod_pos : 0 < μ.real U * (g p / 2) := mul_pos hreal_pos (half_pos hpos)
  linarith

/-- If `g : M → ℝ` is continuous and strictly positive on a nonempty compact space with a
finite open-positive Borel measure, then `0 < ∫ g dμ`. -/
lemma integral_pos_of_continuous_pos
    {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    [Nonempty M] {μ : Measure M} [IsFiniteMeasure μ] [Measure.IsOpenPosMeasure μ]
    {g : M → ℝ} (hg_cont : Continuous g) (hg_pos : ∀ p, 0 < g p) :
    0 < ∫ p, g p ∂μ := by
  have hg_nn : ∀ p, 0 ≤ g p := fun p ↦ (hg_pos p).le
  have hnn : 0 ≤ ∫ p, g p ∂μ := integral_nonneg hg_nn
  refine lt_of_le_of_ne hnn ?_
  intro h0
  obtain ⟨p0⟩ := ‹Nonempty M›
  have hgp0 : g p0 = 0 :=
    eq_zero_of_integral_eq_zero_of_continuous_nonneg hg_cont hg_nn h0.symm p0
  linarith [hg_pos p0]

/-! ### 2. Global Continuous Phase Lift on Simply Connected Locally Path-Connected Spaces -/

/-- If `‖z‖ = 1` and `‖w‖ = 1` and `‖z - w‖ < 1`, then `z / w` lies in the slit plane
(`0 < (z / w).re`). -/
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
    have hy' : |α₁ y - α₂ y| < Real.pi := hy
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
      simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_mul, sub_zero,
        Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat] at him
      linarith
    have hk0 : k = 0 := by
      rw [hk_real, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hy'
      have hk_abs : |(k : ℝ)| < 1 / 2 := by nlinarith [Real.pi_pos]
      have h1 : (-1 : ℝ) < (k : ℝ) ∧ (k : ℝ) < 1 := abs_lt.mp (by linarith)
      have h1' : (-1 : ℤ) < k := by exact_mod_cast h1.1
      have h2' : k < (1 : ℤ) := by exact_mod_cast h1.2
      omega
    rw [hk0, Int.cast_zero, zero_mul] at hk_real
    exact sub_eq_zero.mp hk_real
  have hS_univ : S = Set.univ :=
    IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨x0, h0⟩
  intro x
  have : x ∈ S := by rw [hS_univ]; trivial
  exact this

/-- Clamping map from `ℝ` to the unit interval `I`. -/
def clampUnitI (t : ℝ) : I :=
  ⟨min 1 (max 0 t), ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩⟩

lemma continuous_clampUnitI : Continuous clampUnitI :=
  Continuous.subtype_mk (continuous_const.min (continuous_const.max continuous_id)) _

lemma clampUnitI_of_mem {t : ℝ} (ht : t ∈ I) : clampUnitI t = ⟨t, ht⟩ := by
  ext; dsimp [clampUnitI]; rw [max_eq_right ht.1, min_eq_right ht.2]

/-- Every continuous map `γ : I → ℂ` into the unit circle admits a continuous phase lift
`β : I → ℝ` starting at any `α0` with `exp(α0 * I) = γ 0`. -/
lemma exists_path_phase_lift (γ : C(I, ℂ)) (hγ_norm : ∀ t, ‖γ t‖ = 1)
    (α0 : ℝ) (hα0 : Complex.exp ((α0 : ℂ) * Complex.I) = γ 0) :
    ∃ β : C(I, ℝ), β 0 = α0 ∧ ∀ t, Complex.exp ((β t : ℂ) * Complex.I) = γ t := by
  have hunif : UniformContinuous γ := CompactSpace.uniformContinuous_of_continuous γ.continuous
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
      have ha_mem : a ∈ I :=
        ⟨by positivity, (div_le_one hN').mpr (by exact_mod_cast Nat.le_of_succ_le hk)⟩
      have hb_le1 : b ≤ 1 := (div_le_one hN').mpr (by exact_mod_cast hk)
      have ha_le_b : a ≤ b := by
        dsimp [a, b]; gcongr; exact_mod_cast Nat.le_succ k
      let β' : ℝ → ℝ := fun t ↦
        if t ≤ a then β t
        else β a + Complex.arg (γ (clampUnitI t) / γ ⟨a, ha_mem⟩)
      have hclose : ∀ t ∈ Set.Icc a b, γ (clampUnitI t) / γ ⟨a, ha_mem⟩ ∈ Complex.slitPlane := by
        intro t ht
        have ht_cl : (clampUnitI t : ℝ) = t := by
          dsimp [clampUnitI]
          rw [max_eq_right (le_trans ha_mem.1 ht.1), min_eq_right (le_trans ht.2 hb_le1)]
        have hdist : dist (clampUnitI t) ⟨a, ha_mem⟩ < δ := by
          rw [Subtype.dist_eq, Real.dist_eq, ht_cl, abs_of_nonneg (sub_nonneg.mpr ht.1)]
          have hba : b - a = 1 / (N : ℝ) := by dsimp [a, b]; push_cast; ring
          linarith [ht.2]
        have hγ_dist : ‖γ (clampUnitI t) - γ ⟨a, ha_mem⟩‖ < 1 := by
          simpa [dist_eq_norm] using hδ hdist
        exact slitPlane_div_of_norm_sub_lt_one (hγ_norm _) (hγ_norm _) hγ_dist
      have hright_cont : ContinuousOn (fun t : ℝ ↦
          β a + Complex.arg (γ (clampUnitI t) / γ ⟨a, ha_mem⟩)) (Set.Icc a b) := by
        intro t ht
        have hmap : Continuous (fun s : ℝ ↦ γ (clampUnitI s) / γ ⟨a, ha_mem⟩) :=
          (γ.continuous.comp continuous_clampUnitI).div_const _
        have harg : ContinuousAt (fun s : ℝ ↦ Complex.arg (γ (clampUnitI s) / γ ⟨a, ha_mem⟩)) t :=
          ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg (hclose t ht))
            hmap.continuousAt
        exact (continuousAt_const.add harg).continuousWithinAt
      have hmatch : β a = β a + Complex.arg (γ (clampUnitI a) / γ ⟨a, ha_mem⟩) := by
        have hne : γ ⟨a, ha_mem⟩ ≠ 0 := by
          intro h0; have := hγ_norm ⟨a, ha_mem⟩; rw [h0, norm_zero] at this; norm_num at this
        rw [clampUnitI_of_mem ha_mem, div_self hne, Complex.arg_one, add_zero]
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
            rw [if_pos hta, hteq]
            exact hmatch
          · rw [if_neg hta]
      refine ⟨β', hβ'_cont, ?_, ?_⟩
      · dsimp [β']; rw [if_pos ha_mem.1, hβ0]
      · intro t ht htI
        dsimp [β']
        by_cases hta : t ≤ a
        · rw [if_pos hta]
          exact hβ_lift t ⟨ht.1, hta⟩ htI
        · rw [if_neg hta]
          rw [clampUnitI_of_mem htI, Complex.ofReal_add, add_mul, Complex.exp_add,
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
  have hH0 : ∀ s : I, H (s, 0) = p0 := fun s ↦ by
    have := H.prop' s 0 (Or.inl rfl); simpa using this
  have hH1 : ∀ s : I, H (s, 1) = p := fun s ↦ by
    have := H.prop' s 1 (Or.inr rfl); simpa using this
  have hlift : ∀ s : I, ∃ β : C(I, ℝ), β 0 = α0 ∧
      ∀ t : I, Complex.exp ((β t : ℂ) * Complex.I) = u (H (s, t)) := by
    intro s
    refine exists_path_phase_lift ⟨fun t ↦ u (H (s, t)),
      hu_cont.comp (H.continuous.comp (continuous_const.prodMk continuous_id))⟩
      (fun t ↦ hu_norm _) α0 ?_
    simpa [hH0 s] using hα0
  choose βs hβs0 hβs_lift using hlift
  have hH_unif : UniformContinuous (fun q : I × I ↦ u (H q)) :=
    CompactSpace.uniformContinuous_of_continuous (hu_cont.comp H.continuous)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp hH_unif 1 zero_lt_one
  have hloc : IsLocallyConstant (fun s : I ↦ βs s 1) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro s0
    refine Filter.mem_of_superset (Metric.ball_mem_nhds s0 hδ_pos) fun s hs ↦ ?_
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
      exact ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg (hslit t)) hmap.continuousAt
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
        rw [hH0 s, hH0 s0, div_self, Complex.arg_one]
        intro h0; have := hu_norm p0; rw [h0, norm_zero] at this; norm_num at this
    have h1 := heq_t 1
    dsimp [g] at h1
    rw [hH1 s, hH1 s0, div_self, Complex.arg_one] at h1
    · exact sub_eq_zero.mp h1
    · intro h0; have := hu_norm p; rw [h0, norm_zero] at this; norm_num at this
  have hconst := hloc.apply_eq_of_isPreconnected isPreconnected_univ (Set.mem_univ (0 : I))
    (Set.mem_univ (1 : I))
  have hβ0_eq : βs 0 1 = β₁ 1 :=
    phase_lift_unique_of_connected (βs 0).continuous β₁.continuous
      (fun t ↦ by rw [hβs_lift 0 t, H.apply_zero]; rfl) hβ₁ (x0 := 0) (by rw [hβs0 0, hβ₁0]) 1
  have hβ1_eq : βs 1 1 = β₂ 1 :=
    phase_lift_unique_of_connected (βs 1).continuous β₂.continuous
      (fun t ↦ by rw [hβs_lift 1 t, H.apply_one]; rfl) hβ₂ (x0 := 0) (by rw [hβs0 1, hβ₂0]) 1
  linarith

/-- Every nowhere-vanishing continuous function `f : M → ℂ` on a simply connected, locally
path-connected space admits a global continuous phase lift `α : M → ℝ` with
`f p = |f p| exp(i α p)`. -/
lemma exists_continuous_phase_lift
    {M : Type*} [TopologicalSpace M] [SimplyConnectedSpace M] [LocallyPathConnectedSpace M]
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
  obtain ⟨hpc, hhom_all⟩ := simply_connected_iff_paths_homotopic.mp ‹SimplyConnectedSpace M›
  haveI : PathConnectedSpace M := hpc
  obtain ⟨p0⟩ : Nonempty M := inferInstance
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
    let U : Set M := {q | ‖u q - u p‖ < 1}
    have hU_open : IsOpen U := isOpen_lt (hu_cont.sub continuous_const).norm continuous_const
    have hpU : p ∈ U := by dsimp [U]; simp
    obtain ⟨W, ⟨hW_nhds, hW_pc⟩, hWU⟩ :=
      (LocallyPathConnectedSpace.path_connected_basis p).mem_iff.mp (hU_open.mem_nhds hpU)
    obtain ⟨V, hVW, hV_open, hpV⟩ := mem_nhds_iff.mp hW_nhds
    have hloc_eq : ∀ q ∈ V, α q = α p + Complex.arg (u q / u p) := by
      intro q hqV
      obtain ⟨γV, hγV⟩ := hW_pc.joinedIn p (hVW hpV) q (hVW hqV)
      let γtot : Path p0 q := (hjoined p).somePath.trans γV
      have harg_cont : Continuous (fun t : I ↦ Complex.arg (u (γV t) / u p)) := by
        rw [continuous_iff_continuousAt]
        intro t
        have hmap : Continuous (fun r : I ↦ u (γV r) / u p) :=
          (hu_cont.comp γV.continuous).div_const _
        have hslit : u (γV t) / u p ∈ Complex.slitPlane :=
          slitPlane_div_of_norm_sub_lt_one (hu_norm _) (hu_norm _) (hWU (hγV t))
        exact ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg hslit) hmap.continuousAt
      let β2 : C(I, ℝ) :=
        ⟨fun t ↦ if (t : ℝ) ≤ 1 / 2 then βp p (clampUnitI (2 * t.1))
          else α p + Complex.arg (u (γV (clampUnitI (2 * t.1 - 1))) / u p), by
          refine continuous_if_le continuous_subtype_val continuous_const ?_ ?_ ?_
          · exact ((βp p).continuous.comp
              (continuous_clampUnitI.comp (continuous_const.mul continuous_subtype_val))).continuousOn
          · exact (continuous_const.add (harg_cont.comp
              (continuous_clampUnitI.comp
                ((continuous_const.mul continuous_subtype_val).sub continuous_const)))).continuousOn
          · intro t ht
            have h2t1 : clampUnitI (2 * t.1) = 1 := by
              ext; dsimp [clampUnitI]; rw [show 2 * t.1 = 1 by linarith]; norm_num
            have h2tm1 : clampUnitI (2 * t.1 - 1) = 0 := by
              ext; dsimp [clampUnitI]; rw [show 2 * t.1 - 1 = 0 by linarith]; norm_num
            rw [h2t1, h2tm1, γV.source, div_self, Complex.arg_one, add_zero]
            intro h0; have := hu_norm p; rw [h0, norm_zero] at this; norm_num at this⟩
      have hβ2_0 : β2 0 = α0 := by
        dsimp [β2]; rw [if_pos (by norm_num)]
        have h0 : clampUnitI (2 * (0 : ℝ)) = 0 := by ext; simp [clampUnitI]
        rw [h0]
        exact hβp0 p
      have hβ2_lift : ∀ t : I, Complex.exp ((β2 t : ℂ) * Complex.I) = u (γtot t) := by
        intro t
        dsimp [β2, γtot, Path.trans]
        split_ifs with h
        · have hmem : 2 * t.1 ∈ I := ⟨by linarith [t.2.1], by linarith⟩
          rw [clampUnitI_of_mem hmem]
          simp only [Path.extend, ContinuousMap.coe_mk, Set.IccExtend_of_mem _ _ hmem]
          exact hβp_lift p ⟨2 * t.1, hmem⟩
        · have hmem : 2 * t.1 - 1 ∈ I := ⟨by linarith, by linarith [t.2.2]⟩
          rw [clampUnitI_of_mem hmem, Complex.ofReal_add, add_mul, Complex.exp_add, hα_exp p]
          simp only [Path.extend, ContinuousMap.coe_mk, Set.IccExtend_of_mem _ _ hmem]
          have hnorm1 : ‖u (γV ⟨2 * t.1 - 1, hmem⟩) / u p‖ = 1 := by
            rw [norm_div, hu_norm, hu_norm, div_one]
          have harg := Complex.norm_mul_exp_arg_mul_I (u (γV ⟨2 * t.1 - 1, hmem⟩) / u p)
          rw [hnorm1, Complex.ofReal_one, one_mul] at harg
          rw [harg]
          have hne : u p ≠ 0 := by
            intro h0; have := hu_norm p; rw [h0, norm_zero] at this; norm_num at this
          exact mul_div_cancel₀ _ hne
      have hhom : (hjoined q).somePath.Homotopic γtot :=
        Quotient.exact (@Subsingleton.elim _ (hhom_all p0 q)
          (Quotient.mk _ (hjoined q).somePath) (Quotient.mk _ γtot))
      have heq := path_phase_lift_homotopic_eq hu_cont hu_norm
        hhom α0 hα0 (βp q) β2 (hβp0 q) (hβp_lift q) hβ2_0 hβ2_lift
      have hβ2_1 : β2 1 = α p + Complex.arg (u q / u p) := by
        dsimp [β2]; rw [if_neg (by norm_num)]
        have h1 : clampUnitI (2 * (1 : ℝ) - 1) = 1 := by
          ext; dsimp [clampUnitI]; norm_num
        rw [h1, γV.target]
      exact heq.trans hβ2_1
    have hcont_rhs : ContinuousAt (fun q ↦ α p + Complex.arg (u q / u p)) p := by
      have hslit : u p / u p ∈ Complex.slitPlane :=
        slitPlane_div_of_norm_sub_lt_one (hu_norm p) (hu_norm p) (by simp)
      exact continuousAt_const.add
        (ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg hslit)
          (hu_cont.div_const (u p)).continuousAt)
    exact hcont_rhs.congr
      (Filter.eventuallyEq_of_mem (hV_open.mem_nhds hpV) fun q hq ↦ (hloc_eq q hq).symm)
  refine ⟨α, hα_cont, fun p ↦ ?_⟩
  have hnorm_ne : (‖f p‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hf_ne p))
  calc f p = (‖f p‖ : ℂ) * u p := (mul_div_cancel₀ _ hnorm_ne).symm
    _ = (‖f p‖ : ℂ) * Complex.exp ((α p : ℂ) * Complex.I) := by rw [← hα_exp p]
    _ = (‖f p‖ : ℂ) * Complex.exp (Complex.I * (α p : ℂ)) := by ring_nf

/-! ### 2b. Smooth Polar Decomposition and Polar Laplace–Beltrami Identity -/

/-- **Smooth polar decomposition**: If `f : M → ℂ` is smooth and nowhere vanishing and `α : M → ℝ`
is a continuous phase lift with `f = |f| e^{iα}`, then both `r = |f|` and `α` are smooth.
Derived directly from local smooth composition (`isSmoothR_of_local_comp₂`). -/
lemma smooth_polar_of_laplacian
    {M : Type*} [TopologicalSpace M] [MeasurableSpace M]
    (L : ClosedRiemannianLaplacian M)
    {f : M → ℂ} {α : M → ℝ}
    (hf_smooth : L.isSmoothC f) (hne : ∀ p, f p ≠ 0) (hα_cont : Continuous α)
    (hpolar : ∀ p, f p = (‖f p‖ : ℂ) * Complex.exp (Complex.I * (α p : ℂ))) :
    L.isSmoothR (fun p ↦ ‖f p‖) ∧ L.isSmoothR α := by
  have hre_s : L.isSmoothR (fun p ↦ (f p).re) := L.isSmoothC_re hf_smooth
  have him_s : L.isSmoothR (fun p ↦ (f p).im) := L.isSmoothC_im hf_smooth
  have hr_smooth : L.isSmoothR (fun p ↦ ‖f p‖) := by
    apply L.isSmoothR_of_local_comp₂
    intro p0
    refine ⟨Set.univ, isOpen_univ, trivial,
      (fun p ↦ (f p).re), (fun p ↦ (f p).im),
      (fun z : ℝ × ℝ ↦ Real.sqrt (z.1 ^ 2 + z.2 ^ 2)),
      {z : ℝ × ℝ | 0 < z.1 ^ 2 + z.2 ^ 2},
      hre_s, him_s,
      isOpen_lt continuous_const ((continuous_fst.pow 2).add (continuous_snd.pow 2)),
      ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).contDiffOn.sqrt (fun z hz ↦ ne_of_gt hz),
      fun p _ ↦ ?_, fun p _ ↦ ?_⟩
    · have hpos : 0 < Complex.normSq (f p) := Complex.normSq_pos.mpr (hne p)
      rw [Complex.normSq_apply] at hpos
      change 0 < (f p).re ^ 2 + (f p).im ^ 2
      nlinarith
    · rw [Complex.norm_def, Complex.normSq_apply]
      congr 1; ring
  refine ⟨hr_smooth, ?_⟩
  apply L.isSmoothR_of_local_comp₂
  intro p0
  set w0 : ℂ := f p0
  have hw0 : w0 ≠ 0 := hne p0
  set a : ℝ := (w0⁻¹).re
  set b : ℝ := (w0⁻¹).im
  have hdiv_re : ∀ p : M, (f p / w0).re = a * (f p).re - b * (f p).im := fun p ↦ by
    rw [div_eq_mul_inv, Complex.mul_re]; dsimp [a, b]; ring
  have hdiv_im : ∀ p : M, (f p / w0).im = a * (f p).im + b * (f p).re := fun p ↦ by
    rw [div_eq_mul_inv, Complex.mul_im]; dsimp [a, b]; ring
  set U : Set M := {p : M | 0 < (f p / w0).re ∧ |α p - α p0| < Real.pi / 2}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const
        (Complex.continuous_re.comp ((L.smoothC_continuous hf_smooth).div_const w0))).inter
      (isOpen_lt ((hα_cont.sub continuous_const).abs) continuous_const)
  have hp0_U : p0 ∈ U := by
    refine ⟨?_, ?_⟩
    · dsimp [w0]; rw [div_self hw0]; norm_num
    · simp [Real.pi_pos]
  set S : Set (ℝ × ℝ) := {z : ℝ × ℝ | 0 < a * z.1 - b * z.2}
  have hS_open : IsOpen S :=
    isOpen_lt continuous_const ((continuous_const.mul continuous_fst).sub (continuous_const.mul continuous_snd))
  set φ : ℝ × ℝ → ℝ := fun z ↦ α p0 + Real.arctan ((a * z.2 + b * z.1) / (a * z.1 - b * z.2))
  have hφ_smooth : ContDiffOn ℝ 2 φ S := by
    have hnum : ContDiffOn ℝ 2 (fun z : ℝ × ℝ ↦ a * z.2 + b * z.1) S :=
      (contDiffOn_const.mul contDiff_snd.contDiffOn).add (contDiffOn_const.mul contDiff_fst.contDiffOn)
    have hden : ContDiffOn ℝ 2 (fun z : ℝ × ℝ ↦ a * z.1 - b * z.2) S :=
      (contDiffOn_const.mul contDiff_fst.contDiffOn).sub (contDiffOn_const.mul contDiff_snd.contDiffOn)
    have hq : ContDiffOn ℝ 2 (fun z : ℝ × ℝ ↦ (a * z.2 + b * z.1) / (a * z.1 - b * z.2)) S :=
      hnum.div hden fun z hz ↦ ne_of_gt hz
    exact contDiffOn_const.add (Real.contDiff_arctan.contDiffOn.comp hq (Set.mapsTo_univ _ _))
  refine ⟨U, hU_open, hp0_U, (fun p ↦ (f p).re), (fun p ↦ (f p).im), φ, S,
    hre_s, him_s, hS_open, hφ_smooth, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · change 0 < a * (f p).re - b * (f p).im
    rw [← hdiv_re p]; exact hp.1
  · dsimp [φ]
    rw [← hdiv_re p, ← hdiv_im p]
    have hratio : f p / w0 = ((‖f p‖ / ‖w0‖ : ℝ) : ℂ) * Complex.exp (Complex.I * ((α p - α p0 : ℝ) : ℂ)) := by
      have h1 := hpolar p
      have h0 := hpolar p0
      have hw0_norm : (‖w0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw0)
      have hexp0 : Complex.exp (Complex.I * (α p0 : ℂ)) ≠ 0 := Complex.exp_ne_zero _
      conv_lhs => rw [h1, show w0 = (‖w0‖ : ℂ) * Complex.exp (Complex.I * (α p0 : ℂ)) from h0]
      rw [Complex.ofReal_div, Complex.ofReal_sub, mul_sub, Complex.exp_sub]
      field_simp [hw0_norm, hexp0]
    have hratio_re : (f p / w0).re = (‖f p‖ / ‖w0‖) * Real.cos (α p - α p0) := by
      rw [hratio, show Complex.I * ((α p - α p0 : ℝ) : ℂ) = ((α p - α p0 : ℝ) : ℂ) * Complex.I by ring,
        Complex.exp_ofReal_mul_I]
      simp only [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have hratio_im : (f p / w0).im = (‖f p‖ / ‖w0‖) * Real.sin (α p - α p0) := by
      rw [hratio, show Complex.I * ((α p - α p0 : ℝ) : ℂ) = ((α p - α p0 : ℝ) : ℂ) * Complex.I by ring,
        Complex.exp_ofReal_mul_I]
      simp only [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have hr_pos : 0 < ‖f p‖ / ‖w0‖ := div_pos (norm_pos_iff.mpr (hne p)) (norm_pos_iff.mpr hw0)
    have htan : (f p / w0).im / (f p / w0).re = Real.tan (α p - α p0) := by
      rw [hratio_im, hratio_re, mul_div_mul_left _ _ hr_pos.ne', Real.tan_eq_sin_div_cos]
    rw [htan, Real.arctan_tan (abs_lt.mp hp.2).1 (abs_lt.mp hp.2).2]
    ring

/-- **Polar product rule for the Laplace–Beltrami operator** (Lemma 3.1, p. 8):
`Δ_M(r e^{iα}) = e^{iα}(Δ_M r - r |∇_M α|² + i(r Δ_M α + 2 g(∇_M r, ∇_M α)))`,
derived directly from complex linearity, the product rule, and the trig chain rules. -/
lemma polar_laplacian_of_laplacian
    {M : Type*} [TopologicalSpace M] [MeasurableSpace M]
    (L : ClosedRiemannianLaplacian M)
    {f : M → ℂ} {r α : M → ℝ}
    (hf_smooth : L.isSmoothC f) (hr_smooth : L.isSmoothR r) (hα_smooth : L.isSmoothR α)
    (hpolar : ∀ p, f p = (r p : ℂ) * Complex.exp (Complex.I * (α p : ℂ)))
    (p : M) :
    L.laplacian f p = Complex.exp (Complex.I * (α p : ℂ)) *
      (((L.laplacianR r p - r p * L.gradInner α α p : ℝ) : ℂ) +
        Complex.I * ((r p * L.laplacianR α p + 2 * L.gradInner r α p : ℝ) : ℂ)) := by
  have hcos_s : L.isSmoothR (fun q ↦ Real.cos (α q)) := by
    apply L.isSmoothR_of_local_comp₂
    intro p0
    exact ⟨Set.univ, isOpen_univ, trivial, α, α, (fun z : ℝ × ℝ ↦ Real.cos z.1), Set.univ,
      hα_smooth, hα_smooth, isOpen_univ,
      Real.contDiff_cos.contDiffOn.comp contDiff_fst.contDiffOn (Set.mapsTo_univ _ _),
      fun _ _ ↦ trivial, fun _ _ ↦ rfl⟩
  have hsin_s : L.isSmoothR (fun q ↦ Real.sin (α q)) := by
    apply L.isSmoothR_of_local_comp₂
    intro p0
    exact ⟨Set.univ, isOpen_univ, trivial, α, α, (fun z : ℝ × ℝ ↦ Real.sin z.1), Set.univ,
      hα_smooth, hα_smooth, isOpen_univ,
      Real.contDiff_sin.contDiffOn.comp contDiff_fst.contDiffOn (Set.mapsTo_univ _ _),
      fun _ _ ↦ trivial, fun _ _ ↦ rfl⟩
  have hre_eq : (fun q ↦ (f q).re) = fun q ↦ r q * Real.cos (α q) := by
    funext q
    rw [hpolar q, show Complex.I * (α q : ℂ) = (α q : ℂ) * Complex.I by ring,
      Complex.exp_ofReal_mul_I]
    simp only [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have him_eq : (fun q ↦ (f q).im) = fun q ↦ r q * Real.sin (α q) := by
    funext q
    rw [hpolar q, show Complex.I * (α q : ℂ) = (α q : ℂ) * Complex.I by ring,
      Complex.exp_ofReal_mul_I]
    simp only [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [L.laplacian_re_im hf_smooth p, hre_eq, him_eq,
    L.laplacianR_mul hr_smooth hcos_s p, L.laplacianR_mul hr_smooth hsin_s p,
    L.laplacianR_comp_cos hα_smooth p, L.laplacianR_comp_sin hα_smooth p,
    L.gradInner_comp_cos hr_smooth hα_smooth p, L.gradInner_comp_sin hr_smooth hα_smooth p,
    show Complex.I * (α p : ℂ) = (α p : ℂ) * Complex.I by ring,
    Complex.exp_ofReal_mul_I]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

/-! ### 3. Polar Conservation Law (Eq. 3.1) and Polar Energy Identity -/

/-- **Equation (3.1) (Polar Conservation Law)**: For a nowhere-vanishing smooth eigenfunction
`f = r e^{iα}` of `Δ_M f + λ f = 0` (`λ ∈ ℝ`), the imaginary part of `e^{-iα}(Δ_M f + λ f) = 0`
gives `r Δ_M α + 2 g(∇_M r, ∇_M α) = 0`, and multiplying by `r` yields the divergence law
`div_M(r² ∇_M α) = r² Δ_M α + g(∇_M(r²), ∇_M α) = 0`. -/
lemma polar_conservation_law
    {M : Type*} [TopologicalSpace M] [MeasurableSpace M]
    (L : ClosedRiemannianLaplacian M)
    {f : M → ℂ} {r α : M → ℝ} {lam : ℝ}
    (hf_smooth : L.isSmoothC f) (hr_smooth : L.isSmoothR r) (hα_smooth : L.isSmoothR α)
    (hpolar : ∀ p, f p = (r p : ℂ) * Complex.exp (Complex.I * (α p : ℂ)))
    (heig : ∀ p, L.laplacian f p + (lam : ℂ) * f p = 0) :
    ∀ p, r p ^ 2 * L.laplacianR α p + L.gradInner (fun q ↦ r q * r q) α p = 0 := by
  intro p
  have hlap := polar_laplacian_of_laplacian L hf_smooth hr_smooth hα_smooth hpolar p
  have he := heig p
  rw [hlap, hpolar p] at he
  have hfac : Complex.exp (Complex.I * (α p : ℂ)) *
      (((L.laplacianR r p - r p * L.gradInner α α p + lam * r p : ℝ) : ℂ) +
        Complex.I * ((r p * L.laplacianR α p + 2 * L.gradInner r α p : ℝ) : ℂ)) = 0 := by
    push_cast at he ⊢
    linear_combination he
  have hinner : ((L.laplacianR r p - r p * L.gradInner α α p + lam * r p : ℝ) : ℂ) +
      Complex.I * ((r p * L.laplacianR α p + 2 * L.gradInner r α p : ℝ) : ℂ) = 0 :=
    (mul_eq_zero.mp hfac).resolve_left (Complex.exp_ne_zero _)
  have him : r p * L.laplacianR α p + 2 * L.gradInner r α p = 0 := by
    have h := congr_arg Complex.im hinner
    simpa using h
  have hleib := L.gradInner_mul_left hr_smooth hr_smooth hα_smooth p
  rw [hleib]
  linear_combination r p * him

/-- **Polar Energy Identity**: Integrating `div_M((α r²) ∇_M α) = α div_M(r² ∇_M α) + r² |∇_M α|²`
over the closed manifold `M` using Green's divergence theorem and Eq. (3.1) yields
`∫_M r² |∇_M α|² dvol = 0`. -/
lemma polar_energy_eq_zero
    {M : Type*} [TopologicalSpace M] [MeasurableSpace M]
    (L : ClosedRiemannianLaplacian M)
    {f : M → ℂ} {r α : M → ℝ} {lam : ℝ}
    (hf_smooth : L.isSmoothC f) (hr_smooth : L.isSmoothR r) (hα_smooth : L.isSmoothR α)
    (hpolar : ∀ p, f p = (r p : ℂ) * Complex.exp (Complex.I * (α p : ℂ)))
    (heig : ∀ p, L.laplacian f p + (lam : ℂ) * f p = 0) :
    ∫ p, r p ^ 2 * L.gradInner α α p ∂L.vol = 0 := by
  have hr2_smooth : L.isSmoothR (fun q ↦ r q * r q) := L.isSmoothR_mul hr_smooth hr_smooth
  have hw_smooth : L.isSmoothR (fun q ↦ α q * (r q * r q)) := L.isSmoothR_mul hα_smooth hr2_smooth
  have hgreen := L.div_mul_grad_integral_zero hw_smooth hα_smooth
  have hcons := polar_conservation_law L hf_smooth hr_smooth hα_smooth hpolar heig
  have hpt : ∀ p, (α p * (r p * r p)) * L.laplacianR α p +
      L.gradInner (fun q ↦ α q * (r q * r q)) α p = r p ^ 2 * L.gradInner α α p := by
    intro p
    rw [L.gradInner_mul_left hα_smooth hr2_smooth hα_smooth p]
    linear_combination α p * hcons p
  simpa [hpt] using hgreen

/-! ### 4. Proof of Lemma 3.1 (General Riemannian Form) -/

/-- **Lemma 3.1 (Zero-Locus Theorem on Closed Simply Connected Riemannian Manifolds)**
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
  haveI := L.connected
  haveI := L.locallyPathConnected
  haveI := L.simplyConnected
  haveI := L.t2
  haveI := L.borel
  haveI := L.vol_pos
  haveI := L.vol_finite
  obtain ⟨p_init, _⟩ := hf_nz
  haveI : Nonempty M := ⟨p_init⟩
  by_contra hno
  push Not at hno
  have hf_cont : Continuous f := L.smoothC_continuous hf_smooth
  obtain ⟨α, hα_cont, hpolar⟩ := exists_continuous_phase_lift hf_cont hno
  obtain ⟨hr_smooth, hα_smooth⟩ := smooth_polar_of_laplacian L hf_smooth hno hα_cont hpolar
  have hpolar_zero : ∫ p, ‖f p‖ ^ 2 * L.gradInner α α p ∂L.vol = 0 :=
    polar_energy_eq_zero L hf_smooth hr_smooth hα_smooth hpolar heig
  have hg_cont : Continuous (fun p ↦ ‖f p‖ ^ 2 * L.gradInner α α p) :=
    (hf_cont.norm.pow 2).mul (L.gradInner_continuous hα_smooth hα_smooth)
  have hg_nonneg : ∀ p, 0 ≤ ‖f p‖ ^ 2 * L.gradInner α α p :=
    fun p ↦ mul_nonneg (sq_nonneg _) (L.gradInner_nonneg α p)
  have hprod0 : ∀ p, ‖f p‖ ^ 2 * L.gradInner α α p = 0 :=
    eq_zero_of_integral_eq_zero_of_continuous_nonneg hg_cont hg_nonneg hpolar_zero
  have hgrad0 : ∀ p, L.gradInner α α p = 0 := fun p ↦
    (mul_eq_zero.mp (hprod0 p)).resolve_left (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hno p)))
  obtain ⟨α0, hα0⟩ := L.const_of_gradNormSq_zero hα_smooth hgrad0
  have hlap_eq : L.laplacian f = fun p ↦ (-(lam : ℂ)) * f p := by
    funext p
    have := heig p
    linear_combination this
  have hlap_int0 : ∫ p, L.laplacian f p ∂L.vol = 0 := L.integral_laplacian_eq_zero hf_smooth
  rw [hlap_eq, integral_const_mul] at hlap_int0
  have hlam_ne : (-(lam : ℂ)) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hlam.ne')
  have hf_int_zero : ∫ p, f p ∂L.vol = 0 := (mul_eq_zero.mp hlap_int0).resolve_left hlam_ne
  have hrot : ∀ p, Complex.exp (-Complex.I * (α0 : ℂ)) * f p = (‖f p‖ : ℂ) := by
    intro p
    have hp := hpolar p
    rw [hα0 p] at hp
    conv_lhs => rw [hp]
    calc Complex.exp (-Complex.I * (α0 : ℂ)) * ((‖f p‖ : ℂ) * Complex.exp (Complex.I * (α0 : ℂ)))
        = (‖f p‖ : ℂ) * (Complex.exp (-Complex.I * (α0 : ℂ)) * Complex.exp (Complex.I * (α0 : ℂ))) := by
          ring
      _ = (‖f p‖ : ℂ) * Complex.exp ((-Complex.I * (α0 : ℂ)) + (Complex.I * (α0 : ℂ))) := by
          rw [← Complex.exp_add]
      _ = (‖f p‖ : ℂ) := by simp
  have hint_norm_zero : ∫ p, (‖f p‖ : ℂ) ∂L.vol = 0 := by
    calc ∫ p, (‖f p‖ : ℂ) ∂L.vol
        = ∫ p, Complex.exp (-Complex.I * (α0 : ℂ)) * f p ∂L.vol := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ (hrot p).symm)
      _ = Complex.exp (-Complex.I * (α0 : ℂ)) * ∫ p, f p ∂L.vol := integral_const_mul _ _
      _ = 0 := by rw [hf_int_zero, mul_zero]
  have hint_norm_real_zero : ∫ p, ‖f p‖ ∂L.vol = 0 := by
    have hintC : Integrable (fun p : M ↦ (‖f p‖ : ℂ)) L.vol :=
      (Complex.continuous_ofReal.comp hf_cont.norm).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hre := Complex.reCLM.integral_comp_comm hintC
    simp only [Complex.reCLM_apply, Complex.ofReal_re] at hre
    rw [hre, hint_norm_zero, Complex.zero_re]
  have hint_pos : 0 < ∫ p, ‖f p‖ ∂L.vol :=
    integral_pos_of_continuous_pos hf_cont.norm (fun p ↦ norm_pos_iff.mpr (hno p))
  linarith

end Hudson
