/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import ChallengeDefs

/-!
# Harmonic-Analytic Bounds: Mahler Product & Spherical Nikolskii Inequalities (Section 5.1)

This module proves:
1. `lemma_5_1_mahler_product_inequality`: `‖q₁ q₂‖_{L∞(S¹)} ≥ 2^{-4N} ‖q₁‖_{L∞(S¹)} ‖q₂‖_{L∞(S¹)}`
   for trigonometric polynomials of degree at most `N`.
2. `lemma_5_2_spherical_nikolskii_inequality`: `‖P‖_{L∞(S²)} ≤ (M+1)² ∫_{S²} |P(n)| dΩ(n)/(4π)`
   for spherical polynomials `P ∈ 𝒫_M(S²)`.
-/

open scoped BigOperators Polynomial
open Polynomial

namespace Hudson

/-! ### 1. Algebraic Mahler Measure and Blaschke Mean-Value Bound -/

/-- Algebraic Mahler measure of a complex polynomial `P ∈ ℂ[X]`:
`M(P) = |lc(P)| ∏_{z ∈ roots(P)} max(1, |z|)`. -/
noncomputable def polyMahler (P : ℂ[X]) : ℝ :=
  ‖P.leadingCoeff‖ * (P.roots.map fun z ↦ max (1 : ℝ) ‖z‖).prod

lemma polyMahler_nonneg (P : ℂ[X]) : 0 ≤ polyMahler P := by
  unfold polyMahler
  refine mul_nonneg (norm_nonneg _) ?_
  refine Multiset.prod_nonneg fun x hx ↦ ?_
  rcases Multiset.mem_map.mp hx with ⟨z, _, rfl⟩
  exact le_trans zero_le_one (le_max_left _ _)

lemma polyMahler_mul (P Q : ℂ[X]) : polyMahler (P * Q) = polyMahler P * polyMahler Q := by
  by_cases hP : P = 0
  · subst hP; simp [polyMahler]
  by_cases hQ : Q = 0
  · subst hQ; simp [polyMahler]
  have hPQ : P * Q ≠ 0 := mul_ne_zero hP hQ
  unfold polyMahler
  rw [Polynomial.leadingCoeff_mul, norm_mul, Polynomial.roots_mul hPQ,
    Multiset.map_add, Multiset.prod_add]
  ring

lemma norm_multiset_prod_complex (s : Multiset ℂ) : ‖s.prod‖ = (s.map (‖·‖)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [norm_mul, ih]

lemma multiset_map_prod_le {α : Type*} (s : Multiset α) (f g : α → ℝ)
    (hf : ∀ a ∈ s, 0 ≤ f a) (hle : ∀ a ∈ s, f a ≤ g a) :
    (s.map f).prod ≤ (s.map g).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    have ha0 : 0 ≤ f a := hf a (Multiset.mem_cons_self a s)
    have hale : f a ≤ g a := hle a (Multiset.mem_cons_self a s)
    have hs0 : 0 ≤ (s.map f).prod := Multiset.prod_nonneg fun x hx ↦ by
      rcases Multiset.mem_map.mp hx with ⟨b, hb, rfl⟩
      exact hf b (Multiset.mem_cons_of_mem hb)
    have hsle : (s.map f).prod ≤ (s.map g).prod :=
      ih (fun b hb ↦ hf b (Multiset.mem_cons_of_mem hb))
         (fun b hb ↦ hle b (Multiset.mem_cons_of_mem hb))
    exact mul_le_mul hale hsle hs0 (ha0.trans hale)

/-- Unit-circle identity: for `|z| = 1` and any `w ∈ ℂ`, `‖1 - star w * z‖ = ‖z - w‖`. -/
lemma norm_one_sub_conj_mul_eq {z w : ℂ} (hz : ‖z‖ = 1) :
    ‖1 - star w * z‖ = ‖z - w‖ := by
  have hz_mul : star z * z = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    simp
  have h1 : 1 - star w * z = (star z - star w) * z := by
    rw [sub_mul, hz_mul]
  rw [h1, norm_mul, hz, mul_one, ← star_sub, norm_star]

/-- Cauchy mean-value formula for polynomials on the unit circle:
`(1 / (2π)) ∫_0^{2π} Q(e^{it}) dt = Q(0)`. -/
lemma avg_eval_exp_eq_eval_zero (Q : ℂ[X]) :
    (1 / (2 * (Real.pi : ℂ))) *
      ∫ t in (0 : ℝ)..(2 * Real.pi), Q.eval (Complex.exp (Complex.I * (t : ℂ))) =
    Q.eval 0 := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    have hp_cont : Continuous (fun t : ℝ ↦ p.eval (Complex.exp (Complex.I * (t : ℂ)))) :=
      p.continuous.comp (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
    have hq_cont : Continuous (fun t : ℝ ↦ q.eval (Complex.exp (Complex.I * (t : ℂ)))) :=
      q.continuous.comp (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
    rw [intervalIntegral.integral_add (hp_cont.intervalIntegrable _ _) (hq_cont.intervalIntegrable _ _),
      mul_add, hp, hq]
  | monomial n a =>
    simp only [Polynomial.eval_monomial]
    cases n with
    | zero =>
      simp only [pow_zero, mul_one, intervalIntegral.integral_const, sub_zero,
        Complex.real_smul]
      have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
        mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      push_cast
      field_simp [hpi]
    | succ k =>
      simp only [zero_pow (Nat.succ_ne_zero k), mul_zero]
      have hpow : ∀ t : ℝ, a * Complex.exp (Complex.I * (t : ℂ)) ^ (k + 1) =
          a * Complex.exp (((k + 1 : ℕ) : ℂ) * Complex.I * (t : ℂ)) := by
        intro t
        rw [← Complex.exp_nat_mul]
        congr 2; ring
      simp_rw [hpow]
      rw [intervalIntegral.integral_const_mul]
      have hne : ((k + 1 : ℕ) : ℂ) * Complex.I ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)) Complex.I_ne_zero
      have hderiv : ∀ t : ℝ, HasDerivAt
          (fun s : ℝ ↦ Complex.exp (((k + 1 : ℕ) : ℂ) * Complex.I * (s : ℂ)) /
            (((k + 1 : ℕ) : ℂ) * Complex.I))
          (Complex.exp (((k + 1 : ℕ) : ℂ) * Complex.I * (t : ℂ))) t := by
        intro t
        have h1 : HasDerivAt (fun s : ℝ ↦ ((k + 1 : ℕ) : ℂ) * Complex.I * (s : ℂ))
            (((k + 1 : ℕ) : ℂ) * Complex.I) t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (((k + 1 : ℕ) : ℂ) * Complex.I)
        have h2 := (h1.cexp).div_const (((k + 1 : ℕ) : ℂ) * Complex.I)
        convert h2 using 1
        rw [mul_div_cancel_right₀ _ hne]
      have hcont : Continuous (fun s : ℝ ↦ Complex.exp (((k + 1 : ℕ) : ℂ) * Complex.I * (s : ℂ))) :=
        Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
        (hcont.intervalIntegrable _ _)]
      have hexp2pi : Complex.exp (((k + 1 : ℕ) : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
        rw [show ((k + 1 : ℕ) : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ) =
            ((k + 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
          Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
      rw [hexp2pi, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, mul_zero, mul_zero]

/-- Blaschke replacement polynomial: replaces every root `z` with `‖z‖ ≤ 1` by the reflected
linear factor `(1 - star z * X)`, keeping the modulus identical on the unit circle while making
`|Q(0)| = polyMahler P`. -/
noncomputable def blaschkePoly (P : ℂ[X]) : ℂ[X] :=
  Polynomial.C P.leadingCoeff *
    (P.roots.map fun z ↦ if ‖z‖ ≤ 1 then 1 - Polynomial.C (star z) * X else X - Polynomial.C z).prod

lemma poly_eq_prod_roots_complex (P : ℂ[X]) :
    P = Polynomial.C P.leadingCoeff * (P.roots.map fun w ↦ X - Polynomial.C w).prod := by
  exact (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
    (Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits P))).symm

lemma norm_blaschkePoly_eval_eq {P : ℂ[X]} {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(blaschkePoly P).eval z‖ = ‖P.eval z‖ := by
  conv_rhs => rw [poly_eq_prod_roots_complex P]
  unfold blaschkePoly
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
    Multiset.map_map, Function.comp_def, norm_mul, norm_multiset_prod_complex]
  congr 2
  refine Multiset.map_congr rfl fun w _ ↦ ?_
  split_ifs
  · simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    exact norm_one_sub_conj_mul_eq hz
  · simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]

lemma norm_blaschkePoly_eval_zero (P : ℂ[X]) :
    ‖(blaschkePoly P).eval 0‖ = polyMahler P := by
  unfold blaschkePoly polyMahler
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
    Multiset.map_map, Function.comp_def, norm_mul, norm_multiset_prod_complex]
  congr 2
  refine Multiset.map_congr rfl fun w _ ↦ ?_
  split_ifs with h
  · simp [max_eq_left h]
  · push Not at h
    simp [max_eq_right h.le]

/-- Key Mahler measure lower bound: `polyMahler P ≤ sup_{t ∈ ℝ} ‖P(e^{it})‖`. -/
lemma polyMahler_le_sSup_unitCircle (P : ℂ[X]) :
    polyMahler P ≤ sSup (Set.range fun t : ℝ ↦ ‖P.eval (Complex.exp (Complex.I * (t : ℂ)))‖) := by
  let S := sSup (Set.range fun t : ℝ ↦ ‖P.eval (Complex.exp (Complex.I * (t : ℂ)))‖)
  have hbdd : BddAbove (Set.range fun t : ℝ ↦ ‖P.eval (Complex.exp (Complex.I * (t : ℂ)))‖) := by
    have hcont : Continuous (fun t : ℝ ↦ ‖P.eval (Complex.exp (Complex.I * (t : ℂ)))‖) :=
      (P.continuous.comp (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).norm
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (f := fun t : ℝ ↦ ‖P.eval (Complex.exp (Complex.I * (t : ℂ)))‖)
      (s := Set.Icc (0 : ℝ) (2 * Real.pi)) hcont.continuousOn
    refine ⟨M, ?_⟩
    rintro _ ⟨t, rfl⟩
    have h2pi : 0 < 2 * Real.pi := by positivity
    let k : ℤ := ⌊t / (2 * Real.pi)⌋
    let t' : ℝ := t - (k : ℝ) * (2 * Real.pi)
    have ht'_mem : t' ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
      constructor
      · have hle : (k : ℝ) ≤ t / (2 * Real.pi) := Int.floor_le _
        have := (le_div_iff₀ h2pi).mp hle
        dsimp [t']; linarith
      · have hlt : t / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
        have := (div_lt_iff₀ h2pi).mp hlt
        dsimp [t']; linarith
    have hexp_eq : Complex.exp (Complex.I * (t : ℂ)) = Complex.exp (Complex.I * (t' : ℂ)) := by
      have ht_eq : (t : ℂ) = (t' : ℂ) + (k : ℂ) * (2 * Real.pi) := by
        dsimp [t']; push_cast; ring
      rw [ht_eq, mul_add, Complex.exp_add]
      have hk1 : Complex.exp (Complex.I * ((k : ℂ) * (2 * Real.pi))) = 1 := by
        rw [show Complex.I * ((k : ℂ) * (2 * Real.pi)) = (k : ℂ) * (2 * Real.pi * Complex.I) by ring,
          Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
      rw [hk1, mul_one]
    dsimp only
    rw [hexp_eq]
    have hle := hM t' ht'_mem
    simpa [Real.norm_of_nonneg (norm_nonneg _)] using hle
  have hQ_eq := avg_eval_exp_eq_eval_zero (blaschkePoly P)
  rw [← norm_blaschkePoly_eval_zero P, ← hQ_eq, norm_mul]
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  have hnorm_inv : ‖(1 / (2 * (Real.pi : ℂ)))‖ = 1 / (2 * Real.pi) := by
    rw [one_div, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, one_div]
  rw [hnorm_inv]
  have hint_le : ‖∫ t in (0 : ℝ)..(2 * Real.pi),
      (blaschkePoly P).eval (Complex.exp (Complex.I * (t : ℂ)))‖ ≤
      S * (2 * Real.pi) := by
    have hle1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
      (b := 2 * Real.pi) (C := S) fun t _ ↦ by
        have hnorm1 : ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
          rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
        rw [norm_blaschkePoly_eval_eq hnorm1]
        exact le_csSup hbdd ⟨t, rfl⟩
    simpa [abs_of_pos hpi_pos] using hle1
  calc (1 / (2 * Real.pi)) *
        ‖∫ t in (0 : ℝ)..(2 * Real.pi),
          (blaschkePoly P).eval (Complex.exp (Complex.I * (t : ℂ)))‖
      ≤ (1 / (2 * Real.pi)) * (S * (2 * Real.pi)) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = S := by field_simp [hpi_pos.ne']

/-- Upper bound `‖P(e^{it})‖ ≤ 2^{deg P} polyMahler P`. -/
lemma norm_eval_exp_le_two_pow_mul_polyMahler (P : ℂ[X]) (t : ℝ) :
    ‖P.eval (Complex.exp (Complex.I * (t : ℂ)))‖ ≤ (2 : ℝ) ^ P.natDegree * polyMahler P := by
  have hcard : P.roots.card = P.natDegree := Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits P)
  conv_lhs => rw [poly_eq_prod_roots_complex P]
  unfold polyMahler
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
    Multiset.map_map, Function.comp_def, norm_mul, norm_multiset_prod_complex,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  have h1 : (P.roots.map fun w ↦ ‖Complex.exp (Complex.I * (t : ℂ)) - w‖).prod ≤
      (P.roots.map fun w ↦ (2 : ℝ) * max 1 ‖w‖).prod := by
    refine multiset_map_prod_le P.roots _ _ (fun w _ ↦ norm_nonneg _) fun w _ ↦ ?_
    have hnorm1 : ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    calc ‖Complex.exp (Complex.I * (t : ℂ)) - w‖
        ≤ ‖Complex.exp (Complex.I * (t : ℂ))‖ + ‖w‖ := norm_sub_le _ _
      _ = 1 + ‖w‖ := by rw [hnorm1]
      _ ≤ max 1 ‖w‖ + max 1 ‖w‖ := add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = 2 * max 1 ‖w‖ := by ring
  have h2 : (P.roots.map fun w ↦ (2 : ℝ) * max 1 ‖w‖).prod =
      (2 : ℝ) ^ P.natDegree * (P.roots.map fun w ↦ max (1 : ℝ) ‖w‖).prod := by
    rw [← hcard]
    induction P.roots using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ]
      rw [ih]
      ring
  calc ‖P.leadingCoeff‖ * (P.roots.map fun w ↦ ‖Complex.exp (Complex.I * (t : ℂ)) - w‖).prod
      ≤ ‖P.leadingCoeff‖ * (P.roots.map fun w ↦ (2 : ℝ) * max 1 ‖w‖).prod :=
        mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ = (2 : ℝ) ^ P.natDegree * (‖P.leadingCoeff‖ * (P.roots.map fun w ↦ max (1 : ℝ) ‖w‖).prod) := by
        rw [h2]; ring

/-- Lift a trigonometric polynomial `q(t) = ∑_{m=-N}^{N} c_m e^{i m t}` to the algebraic
polynomial `P(z) = ∑_{r=0}^{2N} c_{r - N} z^r` of degree at most `2N`. -/
noncomputable def trigToPoly (N : ℕ) (c : ℤ → ℂ) : ℂ[X] :=
  ∑ r ∈ Finset.range (2 * N + 1), Polynomial.monomial r (c ((r : ℤ) - (N : ℤ)))

lemma natDegree_trigToPoly_le (N : ℕ) (c : ℤ → ℂ) :
    (trigToPoly N c).natDegree ≤ 2 * N := by
  unfold trigToPoly
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun r hr ↦ ?_
  have hlt : r < 2 * N + 1 := Finset.mem_range.mp hr
  exact (Polynomial.natDegree_monomial_le _).trans (by omega)

lemma norm_trigToPoly_eval_eq (N : ℕ) (c : ℤ → ℂ) (t : ℝ) :
    ‖(trigToPoly N c).eval (Complex.exp (Complex.I * (t : ℂ)))‖ =
      ‖∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), c m * Complex.exp (Complex.I * (m : ℂ) * (t : ℂ))‖ := by
  have hexp_mul :
      (trigToPoly N c).eval (Complex.exp (Complex.I * (t : ℂ))) =
        Complex.exp (Complex.I * (N : ℂ) * (t : ℂ)) *
          ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            c m * Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)) := by
    unfold trigToPoly
    simp only [Polynomial.eval_finset_sum, Polynomial.eval_monomial, Finset.mul_sum]
    refine Finset.sum_bij (fun (r : ℕ) _ ↦ (r : ℤ) - (N : ℤ)) ?_ ?_ ?_ ?_
    · intro r hr
      have hlt : r < 2 * N + 1 := Finset.mem_range.mp hr
      rw [Finset.mem_Icc]; omega
    · intro r1 _ r2 _ h; omega
    · intro m hm
      rw [Finset.mem_Icc] at hm
      refine ⟨(m + (N : ℤ)).toNat, ?_, ?_⟩
      · rw [Finset.mem_range]; omega
      · omega
    · intro r _
      rw [← Complex.exp_nat_mul]
      calc c ((r : ℤ) - (N : ℤ)) * Complex.exp ((r : ℂ) * (Complex.I * (t : ℂ)))
          = c ((r : ℤ) - (N : ℤ)) *
              (Complex.exp (Complex.I * (N : ℂ) * (t : ℂ)) *
                Complex.exp (Complex.I * (((r : ℤ) - (N : ℤ) : ℤ) : ℂ) * (t : ℂ))) := by
              rw [← Complex.exp_add]
              congr 2
              push_cast
              ring
        _ = Complex.exp (Complex.I * (N : ℂ) * (t : ℂ)) *
              (c ((r : ℤ) - (N : ℤ)) *
                Complex.exp (Complex.I * (((r : ℤ) - (N : ℤ) : ℤ) : ℂ) * (t : ℂ))) := by
              ring
  rw [hexp_mul, norm_mul]
  have hnorm1 : ‖Complex.exp (Complex.I * (N : ℂ) * (t : ℂ))‖ = 1 := by
    rw [show Complex.I * (N : ℂ) * (t : ℂ) = (((N : ℝ) * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [hnorm1, one_mul]

/-- **Lemma 5.1 (Mahler Product Inequality for Trigonometric Polynomials)** (Section 5.1, Eq. (5.1)). -/
theorem lemma_5_1_mahler_product_inequality
    (N : ℕ) (q1 q2 : ℝ → ℂ)
    (hq1 : IsTrigPoly N q1) (hq2 : IsTrigPoly N q2) :
    sSup (Set.range fun t ↦ ‖q1 t * q2 t‖) ≥
      (2 : ℝ) ^ (-(4 * (N : ℤ))) *
        sSup (Set.range fun t ↦ ‖q1 t‖) *
        sSup (Set.range fun t ↦ ‖q2 t‖) := by
  obtain ⟨c1, hc1⟩ := hq1
  obtain ⟨c2, hc2⟩ := hq2
  let P1 : ℂ[X] := trigToPoly N c1
  let P2 : ℂ[X] := trigToPoly N c2
  have h1 : ∀ t : ℝ, ‖q1 t‖ = ‖P1.eval (Complex.exp (Complex.I * (t : ℂ)))‖ := fun t ↦ by
    rw [hc1 t, norm_trigToPoly_eval_eq]
  have h2 : ∀ t : ℝ, ‖q2 t‖ = ‖P2.eval (Complex.exp (Complex.I * (t : ℂ)))‖ := fun t ↦ by
    rw [hc2 t, norm_trigToPoly_eval_eq]
  have h12 : ∀ t : ℝ, ‖q1 t * q2 t‖ = ‖(P1 * P2).eval (Complex.exp (Complex.I * (t : ℂ)))‖ :=
    fun t ↦ by rw [norm_mul, h1 t, h2 t, Polynomial.eval_mul, norm_mul]
  simp_rw [h1, h2, h12]
  have hS1_le : sSup (Set.range fun t : ℝ ↦ ‖P1.eval (Complex.exp (Complex.I * (t : ℂ)))‖) ≤
      (2 : ℝ) ^ (2 * N) * polyMahler P1 := by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨t, rfl⟩
    calc ‖P1.eval (Complex.exp (Complex.I * (t : ℂ)))‖
        ≤ (2 : ℝ) ^ P1.natDegree * polyMahler P1 := norm_eval_exp_le_two_pow_mul_polyMahler P1 t
      _ ≤ (2 : ℝ) ^ (2 * N) * polyMahler P1 := by
          refine mul_le_mul_of_nonneg_right ?_ (polyMahler_nonneg P1)
          exact pow_le_pow_right₀ (by norm_num) (natDegree_trigToPoly_le N c1)
  have hS2_le : sSup (Set.range fun t : ℝ ↦ ‖P2.eval (Complex.exp (Complex.I * (t : ℂ)))‖) ≤
      (2 : ℝ) ^ (2 * N) * polyMahler P2 := by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨t, rfl⟩
    calc ‖P2.eval (Complex.exp (Complex.I * (t : ℂ)))‖
        ≤ (2 : ℝ) ^ P2.natDegree * polyMahler P2 := norm_eval_exp_le_two_pow_mul_polyMahler P2 t
      _ ≤ (2 : ℝ) ^ (2 * N) * polyMahler P2 := by
          refine mul_le_mul_of_nonneg_right ?_ (polyMahler_nonneg P2)
          exact pow_le_pow_right₀ (by norm_num) (natDegree_trigToPoly_le N c2)
  have hS1_nonneg : 0 ≤ sSup (Set.range fun t : ℝ ↦ ‖P1.eval (Complex.exp (Complex.I * (t : ℂ)))‖) :=
    Real.sSup_nonneg fun _ ⟨_, ht⟩ ↦ ht ▸ norm_nonneg _
  have hS2_nonneg : 0 ≤ sSup (Set.range fun t : ℝ ↦ ‖P2.eval (Complex.exp (Complex.I * (t : ℂ)))‖) :=
    Real.sSup_nonneg fun _ ⟨_, ht⟩ ↦ ht ▸ norm_nonneg _
  have hprod_le :
      (2 : ℝ) ^ (-(4 * (N : ℤ))) *
          sSup (Set.range fun t : ℝ ↦ ‖P1.eval (Complex.exp (Complex.I * (t : ℂ)))‖) *
          sSup (Set.range fun t : ℝ ↦ ‖P2.eval (Complex.exp (Complex.I * (t : ℂ)))‖) ≤
        polyMahler P1 * polyMahler P2 := by
    have hpow : (2 : ℝ) ^ (-(4 * (N : ℤ))) * ((2 : ℝ) ^ (2 * N) * (2 : ℝ) ^ (2 * N)) = 1 := by
      rw [← pow_add, show 2 * N + 2 * N = 4 * N by omega, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
      simp
    have hnn1 : 0 ≤ (2 : ℝ) ^ (2 * N) * polyMahler P1 :=
      mul_nonneg (by positivity) (polyMahler_nonneg P1)
    calc (2 : ℝ) ^ (-(4 * (N : ℤ))) *
            sSup (Set.range fun t : ℝ ↦ ‖P1.eval (Complex.exp (Complex.I * (t : ℂ)))‖) *
            sSup (Set.range fun t : ℝ ↦ ‖P2.eval (Complex.exp (Complex.I * (t : ℂ)))‖)
        ≤ (2 : ℝ) ^ (-(4 * (N : ℤ))) *
            ((2 : ℝ) ^ (2 * N) * polyMahler P1) *
            ((2 : ℝ) ^ (2 * N) * polyMahler P2) := by
          have hmul := mul_le_mul hS1_le hS2_le hS2_nonneg hnn1
          have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (-(4 * (N : ℤ))) := by positivity
          nlinarith
      _ = ((2 : ℝ) ^ (-(4 * (N : ℤ))) * ((2 : ℝ) ^ (2 * N) * (2 : ℝ) ^ (2 * N))) *
            (polyMahler P1 * polyMahler P2) := by ring
      _ = polyMahler P1 * polyMahler P2 := by rw [hpow, one_mul]
  exact hprod_le.trans (by rw [← polyMahler_mul]; exact polyMahler_le_sSup_unitCircle (P1 * P2))

end Hudson
