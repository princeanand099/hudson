/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import ChallengeDefs
import Hudson.Basic
import Hudson.RotHelpers
import Hudson.SphereIntegral

/-!
# Discrete Chebyshev Polynomials & Adjoint Casimir Eigenvalue Equation

Constructs the Gram–Schmidt orthonormal discrete Chebyshev polynomials `discPoly twoJ l` on
`{-j, ..., j}`, defines `generalSWKernel twoJ ε`, and proves that `q_l(J_z)` is an eigenvector
of `adCasimir` with eigenvalue `l(l + 1)` via the discrete Sturm–Liouville operator `sturmPoly`.
-/

open scoped Matrix ComplexConjugate BigOperators Polynomial
open Polynomial

namespace Hudson

/-! ### 1. Discrete Inner Product & Gram–Schmidt Orthonormal Polynomials `q_l` -/

/-- Discrete inner product `⟨p, q⟩ = ∑_{k=0}^{2j} p(m_k) q(m_k)` on `ℝ[X]`. -/
noncomputable def discIP (twoJ : ℕ) (p q : ℝ[X]) : ℝ :=
  ∑ k : Fin (twoJ + 1), p.eval (spinM twoJ k) * q.eval (spinM twoJ k)

lemma discIP_comm (twoJ : ℕ) (p q : ℝ[X]) : discIP twoJ p q = discIP twoJ q p := by
  unfold discIP; refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

lemma discIP_add_left (twoJ : ℕ) (p1 p2 q : ℝ[X]) :
    discIP twoJ (p1 + p2) q = discIP twoJ p1 q + discIP twoJ p2 q := by
  unfold discIP; simp only [eval_add, add_mul, Finset.sum_add_distrib]

lemma discIP_sub_left (twoJ : ℕ) (p1 p2 q : ℝ[X]) :
    discIP twoJ (p1 - p2) q = discIP twoJ p1 q - discIP twoJ p2 q := by
  unfold discIP; simp only [eval_sub, sub_mul, Finset.sum_sub_distrib]

lemma discIP_smul_left (twoJ : ℕ) (c : ℝ) (p q : ℝ[X]) :
    discIP twoJ (C c * p) q = c * discIP twoJ p q := by
  unfold discIP; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by
    simp [eval_mul, eval_C]; ring

lemma discIP_sum_left {ι : Type*} (s : Finset ι) (twoJ : ℕ) (f : ι → ℝ[X]) (q : ℝ[X]) :
    discIP twoJ (∑ i ∈ s, f i) q = ∑ i ∈ s, discIP twoJ (f i) q := by
  unfold discIP
  simp only [eval_finset_sum, Finset.sum_mul]
  exact Finset.sum_comm

lemma discIP_self_nonneg (twoJ : ℕ) (p : ℝ[X]) : 0 ≤ discIP twoJ p p :=
  Finset.sum_nonneg fun k _ ↦ mul_self_nonneg _

lemma spinM_injective (twoJ : ℕ) : Function.Injective (spinM twoJ) := by
  intro i k h
  unfold spinM at h
  have hcast : (i : ℝ) = (k : ℝ) := by linarith
  exact Fin.ext (by exact_mod_cast hcast)

lemma discIP_self_pos_of_deg_le {twoJ : ℕ} {p : ℝ[X]} (hp : p ≠ 0) (hdeg : p.natDegree ≤ twoJ) :
    0 < discIP twoJ p p := by
  by_contra hle
  push Not at hle
  have hzero : discIP twoJ p p = 0 := le_antisymm hle (discIP_self_nonneg twoJ p)
  have hall : ∀ k : Fin (twoJ + 1), p.eval (spinM twoJ k) = 0 := by
    intro k
    have hk := Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_self_nonneg (p.eval (spinM twoJ i)))
    have hsq : p.eval (spinM twoJ k) * p.eval (spinM twoJ k) = 0 := (hk.mp hzero) k (Finset.mem_univ k)
    exact mul_self_eq_zero.mp hsq
  have hcard : twoJ + 1 ≤ p.roots.toFinset.card := by
    have hinj : Set.InjOn (spinM twoJ) (Finset.univ : Finset (Fin (twoJ + 1))) :=
      (spinM_injective twoJ).injOn
    have hsub : Finset.image (spinM twoJ) Finset.univ ⊆ p.roots.toFinset := by
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨k, _, rfl⟩ := hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
      exact hall k
    calc twoJ + 1 = (Finset.univ : Finset (Fin (twoJ + 1))).card := by simp
      _ = (Finset.image (spinM twoJ) Finset.univ).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ p.roots.toFinset.card := Finset.card_le_card hsub
  have hle_deg : p.roots.toFinset.card ≤ p.natDegree :=
    (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' p)
  omega

/-- Existence of Gram–Schmidt orthonormal real polynomials `q_0, ..., q_{twoJ}` on `{m_k}`
with `natDegree (q l) = l`, `leadingCoeff (q l) > 0`, and `⟨q l, q l'⟩ = δ_{l, l'}`. -/
lemma exists_orthonormal_discPoly (twoJ : ℕ) :
    ∃ q : Fin (twoJ + 1) → ℝ[X],
      (∀ l, (q l).natDegree = l.val ∧ 0 < (q l).leadingCoeff) ∧
      (∀ l l', discIP twoJ (q l) (q l') = if l = l' then 1 else 0) := by
  have hbuild : ∀ n : ℕ, n ≤ twoJ + 1 →
      ∃ q : Fin n → ℝ[X],
        (∀ l, (q l).natDegree = l.val ∧ 0 < (q l).leadingCoeff) ∧
        (∀ l l', discIP twoJ (q l) (q l') = if l = l' then 1 else 0) := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨Fin.elim0, fun l ↦ l.elim0, fun l ↦ l.elim0⟩
    | succ m ih =>
      intro hm
      obtain ⟨q, hdeg, horth⟩ := ih (by omega)
      let r : ℝ[X] := X ^ m - ∑ i : Fin m, C (discIP twoJ (X ^ m) (q i)) * q i
      have hsum_deg : ∀ i : Fin m, (C (discIP twoJ (X ^ m) (q i)) * q i).degree < (m : WithBot ℕ) := by
        intro i
        by_cases hc : discIP twoJ (X ^ m) (q i) = 0
        · rw [hc, map_zero, zero_mul, degree_zero]; exact WithBot.bot_lt_coe m
        · rw [degree_C_mul hc, degree_eq_natDegree (fun h ↦ by rw [h, leadingCoeff_zero] at hdeg; linarith [(hdeg i).2]),
            (hdeg i).1]
          exact WithBot.coe_lt_coe.mpr i.isLt
      have hsum_lt : (∑ i : Fin m, C (discIP twoJ (X ^ m) (q i)) * q i).degree < (m : WithBot ℕ) := by
        refine (degree_sum_le Finset.univ _).trans_lt ?_
        rw [Finset.sup_lt_iff (WithBot.bot_lt_coe m)]
        exact fun i _ ↦ hsum_deg i
      have hr_deg : r.natDegree = m := by
        have hXm : (X ^ m : ℝ[X]).degree = (m : WithBot ℕ) := degree_X_pow m
        have hr_d : r.degree = (m : WithBot ℕ) := by
          dsimp [r]; rw [degree_sub_eq_left_of_degree_lt (by rw [hXm]; exact hsum_lt), hXm]
        exact natDegree_eq_of_degree_eq_some hr_d
      have hr_lc : r.leadingCoeff = 1 := by
        have hXm : (X ^ m : ℝ[X]).degree = (m : WithBot ℕ) := degree_X_pow m
        dsimp [r]
        rw [leadingCoeff_sub_of_degree_lt (by rw [hXm]; exact hsum_lt), leadingCoeff_X_pow]
      have hr_ne : r ≠ 0 := fun h ↦ by rw [h, leadingCoeff_zero] at hr_lc; norm_num at hr_lc
      have hr_pos : 0 < discIP twoJ r r := discIP_self_pos_of_deg_le hr_ne (by omega)
      have hrt_pos : 0 < Real.sqrt (discIP twoJ r r) := Real.sqrt_pos.mpr hr_pos
      let qm : ℝ[X] := C (1 / Real.sqrt (discIP twoJ r r)) * r
      have hqm_deg : qm.natDegree = m := by
        dsimp [qm]
        rw [natDegree_C_mul (by positivity : (1 / Real.sqrt (discIP twoJ r r)) ≠ 0), hr_deg]
      have hqm_lc : 0 < qm.leadingCoeff := by
        dsimp [qm]; rw [leadingCoeff_C_mul, hr_lc, mul_one]; positivity
      have hr_orth : ∀ i : Fin m, discIP twoJ r (q i) = 0 := by
        intro i
        dsimp [r]
        rw [discIP_sub_left, discIP_sum_left]
        have hterm : ∀ k : Fin m, discIP twoJ (C (discIP twoJ (X ^ m) (q k)) * q k) (q i) =
            if k = i then discIP twoJ (X ^ m) (q i) else 0 := fun k ↦ by
          rw [discIP_smul_left, horth k i]
          split_ifs with hki
          · subst hki; rw [mul_one]
          · rw [mul_zero]
        simp_rw [hterm, Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ i), sub_self]
      have hqm_norm : discIP twoJ qm qm = 1 := by
        dsimp [qm]
        rw [discIP_smul_left, discIP_comm, discIP_smul_left, discIP_comm]
        have hsq : Real.sqrt (discIP twoJ r r) ^ 2 = discIP twoJ r r := Real.sq_sqrt hr_pos.le
        field_simp [hrt_pos.ne']
        nlinarith [hsq]
      refine ⟨Fin.snoc q qm, fun l ↦ ?_, fun l l' ↦ ?_⟩
      · refine Fin.lastCases ?_ (fun i ↦ ?_) l
        · simp [Fin.snoc_last, hqm_deg, hqm_lc]
        · simp [Fin.snoc_castSucc, hdeg i]
      · refine Fin.lastCases ?_ (fun i ↦ ?_) l <;> refine Fin.lastCases ?_ (fun k ↦ ?_) l'
        · simp [Fin.snoc_last, hqm_norm]
        · simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.last_eq_castSucc_iff, ↓reduceIte]
          have hne : (Fin.last m : Fin (m + 1)) ≠ k.castSucc := (Fin.castSucc_lt_last k).ne'
          rw [if_neg hne]
          dsimp [qm]; rw [discIP_smul_left, hr_orth k, mul_zero]
        · simp only [Fin.snoc_castSucc, Fin.snoc_last]
          have hne : (i.castSucc : Fin (m + 1)) ≠ Fin.last m := (Fin.castSucc_lt_last i).ne
          rw [if_neg hne, discIP_comm]
          dsimp [qm]; rw [discIP_smul_left, hr_orth i, mul_zero]
        · simp only [Fin.snoc_castSucc, Fin.castSucc_inj]
          exact horth i k
  exact hbuild (twoJ + 1) le_rfl

/-- Canonical orthonormal discrete Chebyshev polynomials `discPoly twoJ l` (`l : Fin (twoJ + 1)`). -/
noncomputable def discPoly (twoJ : ℕ) : Fin (twoJ + 1) → ℝ[X] :=
  Classical.choose (exists_orthonormal_discPoly twoJ)

lemma discPoly_natDegree (twoJ : ℕ) (l : Fin (twoJ + 1)) :
    (discPoly twoJ l).natDegree = l.val :=
  ((Classical.choose_spec (exists_orthonormal_discPoly twoJ)).1 l).1

lemma discPoly_leadingCoeff_pos (twoJ : ℕ) (l : Fin (twoJ + 1)) :
    0 < (discPoly twoJ l).leadingCoeff :=
  ((Classical.choose_spec (exists_orthonormal_discPoly twoJ)).1 l).2

lemma discPoly_orthonormal (twoJ : ℕ) (l l' : Fin (twoJ + 1)) :
    discIP twoJ (discPoly twoJ l) (discPoly twoJ l') = if l = l' then 1 else 0 :=
  (Classical.choose_spec (exists_orthonormal_discPoly twoJ)).2 l l'

/-- Any real polynomial of degree `≤ m` (with `m ≤ twoJ`) is a linear combination of
`discPoly twoJ 0, ..., discPoly twoJ m`. -/
lemma discPoly_span_of_deg_le {twoJ : ℕ} {m : ℕ} (hm : m ≤ twoJ) (p : ℝ[X]) (hp : p.natDegree ≤ m) :
    p = ∑ l : Fin (twoJ + 1), if l.val ≤ m then C (discIP twoJ p (discPoly twoJ l)) * discPoly twoJ l else 0 := by
  have hex : ∀ k : ℕ, k ≤ twoJ → ∀ r : ℝ[X], r.natDegree ≤ k →
      ∃ c : Fin (twoJ + 1) → ℝ, (∀ l, k < l.val → c l = 0) ∧
        r = ∑ l : Fin (twoJ + 1), C (c l) * discPoly twoJ l := by
    intro k
    induction k with
    | zero =>
      intro hk r hr
      have hr0 : r = C (r.coeff 0) := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hr)
      have hq0_deg : (discPoly twoJ ⟨0, by omega⟩).natDegree = 0 := discPoly_natDegree twoJ ⟨0, by omega⟩
      have hq0_lc : 0 < (discPoly twoJ ⟨0, by omega⟩).leadingCoeff := discPoly_leadingCoeff_pos twoJ ⟨0, by omega⟩
      have hq0_eq : discPoly twoJ ⟨0, by omega⟩ = C ((discPoly twoJ ⟨0, by omega⟩).leadingCoeff) := by
        rw [leadingCoeff, hq0_deg]; exact eq_C_of_natDegree_eq_zero hq0_deg
      refine ⟨fun l ↦ if l.val = 0 then r.coeff 0 / (discPoly twoJ ⟨0, by omega⟩).leadingCoeff else 0,
        fun l hl ↦ if_neg (by omega), ?_⟩
      have hsum : ∑ l : Fin (twoJ + 1),
          C (if l.val = 0 then r.coeff 0 / (discPoly twoJ ⟨0, by omega⟩).leadingCoeff else 0) * discPoly twoJ l =
          C (r.coeff 0 / (discPoly twoJ ⟨0, by omega⟩).leadingCoeff) * discPoly twoJ ⟨0, by omega⟩ := by
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · simp
        · intro l _ hl
          have hne : l.val ≠ 0 := fun h ↦ hl (Fin.ext h)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum, hq0_eq, ← map_mul, div_mul_cancel₀ _ hq0_lc.ne', ← hr0]
    | succ k ih =>
      intro hk r hr
      let lk : Fin (twoJ + 1) := ⟨k + 1, by omega⟩
      have hqk_deg : (discPoly twoJ lk).natDegree = k + 1 := discPoly_natDegree twoJ lk
      have hqk_lc : 0 < (discPoly twoJ lk).leadingCoeff := discPoly_leadingCoeff_pos twoJ lk
      let a : ℝ := r.coeff (k + 1) / (discPoly twoJ lk).leadingCoeff
      let r' : ℝ[X] := r - C a * discPoly twoJ lk
      have hr'_deg : r'.natDegree ≤ k := by
        refine natDegree_le_iff_coeff_eq_zero.mpr fun d hd ↦ ?_
        by_cases hdeq : d = k + 1
        · subst hdeq
          have hc : (discPoly twoJ lk).coeff (k + 1) = (discPoly twoJ lk).leadingCoeff := by
            rw [leadingCoeff, hqk_deg]
          simp only [r', coeff_sub, coeff_C_mul, hc, a, div_mul_cancel₀ _ hqk_lc.ne', sub_self]
        · have hgt : k + 1 < d := by omega
          simp only [r', coeff_sub, coeff_C_mul]
          rw [coeff_eq_zero_of_natDegree_lt (hr.trans_lt hgt),
            coeff_eq_zero_of_natDegree_lt (hqk_deg.le.trans_lt hgt), mul_zero, sub_self]
      obtain ⟨c', hc'0, hr'eq⟩ := ih (by omega) r' hr'_deg
      refine ⟨fun l ↦ if l = lk then a else c' l, fun l hl ↦ ?_, ?_⟩
      · have hne : l ≠ lk := fun h ↦ by subst h; dsimp [lk] at hl; omega
        rw [if_neg hne]; exact hc'0 l (by omega)
      · have hr_eq : r = r' + C a * discPoly twoJ lk := by dsimp [r']; ring
        rw [hr_eq, hr'eq]
        have hterm : ∑ l : Fin (twoJ + 1), C (if l = lk then a else c' l) * discPoly twoJ l =
            ∑ l : Fin (twoJ + 1), (C (c' l) * discPoly twoJ l +
              if l = lk then C a * discPoly twoJ lk else 0) := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          by_cases hll : l = lk
          · subst hll; rw [if_pos rfl, if_pos rfl, hc'0 lk (by dsimp [lk]; omega), map_zero, zero_mul, zero_add]
          · rw [if_neg hll, if_neg hll, add_zero]
        rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ lk, if_pos (Finset.mem_univ _)]
  obtain ⟨c, hc0, hp_eq⟩ := hex m hm p hp
  conv_lhs => rw [hp_eq]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hcl : discIP twoJ p (discPoly twoJ l) = c l := by
    rw [hp_eq, discIP_sum_left]
    have ht : ∀ i : Fin (twoJ + 1), discIP twoJ (C (c i) * discPoly twoJ i) (discPoly twoJ l) =
        if i = l then c l else 0 := fun i ↦ by
      rw [discIP_smul_left, discPoly_orthonormal twoJ i l]
      split_ifs with h
      · subst h; rw [mul_one]
      · rw [mul_zero]
    simp_rw [ht, Finset.sum_ite_eq' Finset.univ l, if_pos (Finset.mem_univ _)]
  by_cases hlm : l.val ≤ m
  · rw [if_pos hlm, hcl]
  · rw [if_neg hlm, hc0 l (by omega), map_zero, zero_mul]

/-- `discPoly twoJ 0 = C (1 / √(twoJ + 1))`. -/
lemma discPoly_zero_eq (twoJ : ℕ) :
    discPoly twoJ ⟨0, Nat.succ_pos _⟩ = C (1 / Real.sqrt ((twoJ : ℝ) + 1)) := by
  have hdeg := discPoly_natDegree twoJ ⟨0, Nat.succ_pos _⟩
  have hlc := discPoly_leadingCoeff_pos twoJ ⟨0, Nat.succ_pos _⟩
  have heq : discPoly twoJ ⟨0, Nat.succ_pos _⟩ = C ((discPoly twoJ ⟨0, Nat.succ_pos _⟩).leadingCoeff) := by
    rw [leadingCoeff, hdeg]; exact eq_C_of_natDegree_eq_zero hdeg
  have hnorm := discPoly_orthonormal twoJ ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩
  rw [if_pos rfl, heq] at hnorm
  unfold discIP at hnorm
  simp only [eval_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hnorm
  set a := (discPoly twoJ ⟨0, Nat.succ_pos _⟩).leadingCoeff
  have hpos : (0 : ℝ) < (twoJ : ℝ) + 1 := by positivity
  have ha_sq : a ^ 2 = 1 / ((twoJ : ℝ) + 1) := by
    have : ((twoJ : ℝ) + 1) * (a * a) = 1 := by push_cast at hnorm; exact hnorm
    field_simp [hpos.ne']; linarith
  have ha_eq : a = 1 / Real.sqrt ((twoJ : ℝ) + 1) := by
    have hrt : Real.sqrt ((twoJ : ℝ) + 1) ^ 2 = (twoJ : ℝ) + 1 := Real.sq_sqrt hpos.le
    have hrt_pos : 0 < Real.sqrt ((twoJ : ℝ) + 1) := Real.sqrt_pos.mpr hpos
    have hsq : a ^ 2 = (1 / Real.sqrt ((twoJ : ℝ) + 1)) ^ 2 := by
      rw [ha_sq, div_pow, one_pow, hrt]
    nlinarith [hlc, hrt_pos]
  rw [heq, ha_eq]

/-- Matrix evaluation `p(A) = aeval A p` for a real polynomial `p ∈ ℝ[X]` and `A : SpinOp twoJ`. -/
noncomputable def evalRealPolyOp {twoJ : ℕ} (p : ℝ[X]) (A : SpinOp twoJ) : SpinOp twoJ :=
  Polynomial.aeval A (p.map (algebraMap ℝ ℂ))

lemma evalRealPolyOp_diagonal {twoJ : ℕ} (p : ℝ[X]) (d : Fin (twoJ + 1) → ℝ) :
    evalRealPolyOp p (Matrix.diagonal (fun k ↦ (d k : ℂ))) =
      Matrix.diagonal (fun k ↦ ((p.eval (d k) : ℝ) : ℂ)) := by
  induction p using Polynomial.induction_on' with
  | add p1 p2 ih1 ih2 =>
    simp only [evalRealPolyOp, Polynomial.map_add, map_add, eval_add, Complex.ofReal_add] at ih1 ih2 ⊢
    rw [ih1, ih2, Matrix.diagonal_add]
  | monomial n a =>
    simp only [evalRealPolyOp, Polynomial.map_monomial, Polynomial.aeval_monomial, eval_monomial,
      Matrix.diagonal_pow]
    ext r c
    by_cases hrc : r = c
    · subst hrc
      simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.diagonal_apply]
    · simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.diagonal_apply, hrc]

lemma evalRealPolyOp_isHermitian {twoJ : ℕ} (p : ℝ[X]) {A : SpinOp twoJ} (hA : A.IsHermitian) :
    (evalRealPolyOp p A).IsHermitian := by
  induction p using Polynomial.induction_on' with
  | add p1 p2 ih1 ih2 =>
    simp only [evalRealPolyOp, Polynomial.map_add, map_add] at ih1 ih2 ⊢
    exact ih1.add ih2
  | monomial n a =>
    simp only [evalRealPolyOp, Polynomial.map_monomial, Polynomial.aeval_monomial,
      Algebra.algebraMap_eq_smul_one]
    have hpow : (A ^ n).IsHermitian := by
      induction n with
      | zero => simp [Matrix.IsHermitian]
      | succ k ihk =>
        rw [pow_succ]
        change (A ^ k * A)ᴴ = A ^ k * A
        rw [Matrix.conjTranspose_mul, hA.eq, ihk.eq, Commute.pow_left (Commute.refl A) k]
    change (((a : ℂ) • (1 : SpinOp twoJ)) * A ^ n)ᴴ = ((a : ℂ) • (1 : SpinOp twoJ)) * A ^ n
    rw [Matrix.smul_mul, one_mul, Matrix.conjTranspose_smul, hpow.eq, Complex.star_def, Complex.conj_ofReal]

lemma evalRealPolyOp_conj {twoJ : ℕ} (p : ℝ[X]) (U A : SpinOp twoJ)
    (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1) :
    U * evalRealPolyOp p A * Uᴴ = evalRealPolyOp p (U * A * Uᴴ) := by
  induction p using Polynomial.induction_on' with
  | add p1 p2 ih1 ih2 =>
    simp only [evalRealPolyOp, Polynomial.map_add, map_add, mul_add, add_mul] at ih1 ih2 ⊢
    rw [ih1, ih2]
  | monomial n a =>
    simp only [evalRealPolyOp, Polynomial.map_monomial, Polynomial.aeval_monomial,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, one_mul, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    induction n with
    | zero => simp [hU1]
    | succ k ihk =>
      rw [pow_succ, pow_succ, ← ihk]
      calc U * (A ^ k * A) * Uᴴ
          = (U * A ^ k) * (1 * (A * Uᴴ)) := by simp [Matrix.mul_assoc]
        _ = (U * A ^ k) * ((Uᴴ * U) * (A * Uᴴ)) := by rw [hU2]
        _ = (U * A ^ k * Uᴴ) * (U * A * Uᴴ) := by simp [Matrix.mul_assoc]

/-- The `2^{2j}` Stratonovich–Weyl kernel family `Δ_j^{(ε)}(n) = ∑_l ε_l √((2l+1)/(2j+1)) q_l(n · J)`. -/
noncomputable def generalSWKernel (twoJ : ℕ) (ε : SignVector twoJ) (n : Sphere2) : SpinOp twoJ :=
  ∑ l : Fin (twoJ + 1),
    ((ε.1 l * Real.sqrt ((2 * (l.val : ℝ) + 1) / ((twoJ : ℝ) + 1)) : ℝ) : ℂ) •
      evalRealPolyOp (discPoly twoJ l) (spinDotJ twoJ n.1)

/-! ### 2. Adjoint Casimir Operator & Discrete Sturm–Liouville Eigenvalue Equation -/

/-- Adjoint action `ad_X(A) = X A - A X`. -/
def adOp {twoJ : ℕ} (X A : SpinOp twoJ) : SpinOp twoJ := X * A - A * X

/-- Adjoint Casimir operator `ad(J)²(A) = [J_x,[J_x,A]] + [J_y,[J_y,A]] + [J_z,[J_z,A]]`. -/
noncomputable def adCasimir {twoJ : ℕ} (A : SpinOp twoJ) : SpinOp twoJ :=
  adOp (spinJx twoJ) (adOp (spinJx twoJ) A) +
  adOp (spinJy twoJ) (adOp (spinJy twoJ) A) +
  adOp (spinJz twoJ) (adOp (spinJz twoJ) A)

lemma adOp_add {twoJ : ℕ} (X A B : SpinOp twoJ) : adOp X (A + B) = adOp X A + adOp X B := by
  unfold adOp; rw [mul_add, add_mul]; abel

lemma adOp_smul {twoJ : ℕ} (X : SpinOp twoJ) (c : ℂ) (A : SpinOp twoJ) :
    adOp X (c • A) = c • adOp X A := by
  unfold adOp; rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]

lemma adOp_zero {twoJ : ℕ} (X : SpinOp twoJ) : adOp X 0 = 0 := by
  unfold adOp; simp

lemma adCasimir_add {twoJ : ℕ} (A B : SpinOp twoJ) :
    adCasimir (A + B) = adCasimir A + adCasimir B := by
  unfold adCasimir; simp only [adOp_add]; abel

lemma adCasimir_smul {twoJ : ℕ} (c : ℂ) (A : SpinOp twoJ) :
    adCasimir (c • A) = c • adCasimir A := by
  unfold adCasimir; simp only [adOp_smul, smul_add]

lemma adCasimir_zero {twoJ : ℕ} : adCasimir (0 : SpinOp twoJ) = 0 := by
  unfold adCasimir; simp [adOp_zero]

/-- Hilbert–Schmidt adjoint of `ad_X` is `ad_{Xᴴ}`: `Tr((ad_X A)ᴴ B) = Tr(Aᴴ (ad_{Xᴴ} B))`. -/
lemma trace_conjTranspose_adOp {twoJ : ℕ} (X A B : SpinOp twoJ) :
    ((adOp X A)ᴴ * B).trace = (Aᴴ * adOp Xᴴ B).trace := by
  unfold adOp
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    sub_mul, mul_sub, Matrix.trace_sub, Matrix.trace_sub]
  have h1 : (Aᴴ * Xᴴ * B).trace = (Aᴴ * (Xᴴ * B)).trace := by rw [Matrix.mul_assoc]
  have h2 : (Xᴴ * Aᴴ * B).trace = (Aᴴ * (B * Xᴴ)).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  rw [h1, h2]

/-- `adCasimir` is self-adjoint with respect to the Hilbert–Schmidt inner product. -/
lemma trace_conjTranspose_adCasimir {twoJ : ℕ} (A B : SpinOp twoJ) :
    ((adCasimir A)ᴴ * B).trace = (Aᴴ * adCasimir B).trace := by
  unfold adCasimir
  simp only [Matrix.conjTranspose_add, add_mul, mul_add, Matrix.trace_add]
  have hx := spinJx_isHermitian twoJ
  have hy := spinJy_isHermitian twoJ
  have hz := spinJz_isHermitian twoJ
  rw [trace_conjTranspose_adOp, hx.eq, trace_conjTranspose_adOp, hx.eq,
      trace_conjTranspose_adOp, hy.eq, trace_conjTranspose_adOp, hy.eq,
      trace_conjTranspose_adOp, hz.eq, trace_conjTranspose_adOp, hz.eq]

/-- Ladder-operator identity for `ad(J_x)² + ad(J_y)²`. -/
lemma ad_Jx_sq_add_Jy_sq {twoJ : ℕ} (A : SpinOp twoJ) :
    adOp (spinJx twoJ) (adOp (spinJx twoJ) A) + adOp (spinJy twoJ) (adOp (spinJy twoJ) A) =
      (1 / 2 : ℂ) • (adOp (spinJp twoJ) (adOp (spinJm twoJ) A) +
        adOp (spinJm twoJ) (adOp (spinJp twoJ) A)) := by
  ext r c
  unfold adOp spinJx spinJy
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  simp only [mul_add, add_mul, mul_sub, sub_mul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination
    (((spinJp twoJ * (spinJp twoJ * A) - spinJp twoJ * (A * spinJp twoJ) -
       (spinJp twoJ * A * spinJp twoJ - A * spinJp twoJ * spinJp twoJ)) r c +
      (spinJm twoJ * (spinJm twoJ * A) - spinJm twoJ * (A * spinJm twoJ) -
       (spinJm twoJ * A * spinJm twoJ - A * spinJm twoJ * spinJm twoJ)) r c -
      (spinJp twoJ * (spinJm twoJ * A) - spinJp twoJ * (A * spinJm twoJ) -
       (spinJp twoJ * A * spinJm twoJ - A * spinJp twoJ * spinJm twoJ)) r c -
      (spinJm twoJ * (spinJp twoJ * A) - spinJm twoJ * (A * spinJp twoJ) -
       (spinJm twoJ * A * spinJp twoJ - A * spinJm twoJ * spinJp twoJ)) r c) / 4) * hI2

/-- Discrete Sturm–Liouville polynomial operator `ℒ_j(p)` on `ℝ[X]`. -/
noncomputable def sturmPoly (twoJ : ℕ) (p : ℝ[X]) : ℝ[X] :=
  let j : ℝ := (twoJ : ℝ) / 2
  (C (j * (j + 1)) - X ^ 2 - X) * (p - p.comp (X + 1)) +
  (C (j * (j + 1)) - X ^ 2 + X) * (p - p.comp (X - 1))

lemma sturmPoly_add (twoJ : ℕ) (p q : ℝ[X]) :
    sturmPoly twoJ (p + q) = sturmPoly twoJ p + sturmPoly twoJ q := by
  unfold sturmPoly; simp only [Polynomial.add_comp]; ring

lemma sturmPoly_smul (twoJ : ℕ) (c : ℝ) (p : ℝ[X]) :
    sturmPoly twoJ (C c * p) = C c * sturmPoly twoJ p := by
  unfold sturmPoly; simp only [Polynomial.mul_comp, Polynomial.C_comp]; ring

/-- Leading-term action of `sturmPoly`: `sturmPoly twoJ (X^r) - C (r*(r+1)) * X^r` has degree `< r`. -/
lemma sturmPoly_X_pow_sub_degree_lt (twoJ r : ℕ) :
    (sturmPoly twoJ (X ^ r) - C ((r : ℝ) * ((r : ℝ) + 1)) * X ^ r).degree < (r : WithBot ℕ) := by
  cases r with
  | zero =>
    unfold sturmPoly; simp
  | succ k =>
    cases k with
    | zero =>
      unfold sturmPoly
      simp only [pow_one, Polynomial.X_comp, Nat.cast_one]
      have h0 : (C ((twoJ : ℝ) / 2 * ((twoJ : ℝ) / 2 + 1)) - X ^ 2 - X) * (X - (X + 1)) +
          (C ((twoJ : ℝ) / 2 * ((twoJ : ℝ) / 2 + 1)) - X ^ 2 + X) * (X - (X - 1)) -
          C (1 * (1 + 1)) * X = 0 := by
        rw [show (1 * (1 + 1) : ℝ) = 2 by norm_num, map_ofNat]; ring
      rw [h0, degree_zero]; exact WithBot.bot_lt_coe 1
    | succ m =>
      set r := m + 2
      have hplus : (X + 1 : ℝ[X]) ^ r = X ^ r + C (r : ℝ) * X ^ (r - 1) +
          C ((r : ℝ) * ((r : ℝ) - 1) / 2) * X ^ (r - 2) +
          ∑ i ∈ Finset.range (r - 2), C ((r.choose i : ℕ) : ℝ) * X ^ i := by
        rw [add_pow, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
        have hcr0 : r.choose r = 1 := Nat.choose_self r
        have hcr1 : r.choose (r - 1) = r := by
          have : r = (r - 1) + 1 := by omega
          conv_lhs => rw [this]; rw [Nat.choose_succ_self_right]
        have hcr2 : ((r.choose (r - 2) : ℕ) : ℝ) = (r : ℝ) * ((r : ℝ) - 1) / 2 := by
          have h1 : r.choose (r - 2) = r.choose 2 := by
            rw [← Nat.choose_symm (by omega : 2 ≤ r)]
          rw [h1, Nat.choose_two_right]
          have hd : 2 ∣ r * (r - 1) := Nat.even_mul_pred_self r |>.two_dvd
          rw [Nat.cast_div hd (by norm_num), Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ r),
            Nat.cast_one, Nat.cast_ofNat]
        have hr1 : r - 1 + 1 = r := by omega
        have hr2 : r - 2 + 1 = r - 1 := by omega
        simp only [one_pow, mul_one, hr2, hr1, hcr0, hcr1, Nat.cast_one, map_one, one_mul,
          ← C_eq_natCast]
        rw [hcr2]
        ring
      have hminus : (X - 1 : ℝ[X]) ^ r = X ^ r - C (r : ℝ) * X ^ (r - 1) +
          C ((r : ℝ) * ((r : ℝ) - 1) / 2) * X ^ (r - 2) +
          ∑ i ∈ Finset.range (r - 2), C (((-1 : ℝ) ^ (r - i) * (r.choose i : ℕ) : ℝ)) * X ^ i := by
        rw [sub_eq_add_neg, add_pow, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
        have hcr0 : r.choose r = 1 := Nat.choose_self r
        have hcr1 : r.choose (r - 1) = r := by
          have : r = (r - 1) + 1 := by omega
          conv_lhs => rw [this]; rw [Nat.choose_succ_self_right]
        have hcr2 : ((r.choose (r - 2) : ℕ) : ℝ) = (r : ℝ) * ((r : ℝ) - 1) / 2 := by
          have h1 : r.choose (r - 2) = r.choose 2 := by
            rw [← Nat.choose_symm (by omega : 2 ≤ r)]
          rw [h1, Nat.choose_two_right]
          have hd : 2 ∣ r * (r - 1) := Nat.even_mul_pred_self r |>.two_dvd
          rw [Nat.cast_div hd (by norm_num), Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ r),
            Nat.cast_one, Nat.cast_ofNat]
        have hr1 : r - 1 + 1 = r := by omega
        have hr2 : r - 2 + 1 = r - 1 := by omega
        have hsub0 : r - r = 0 := Nat.sub_self r
        have hsub1 : r - (r - 1) = 1 := by omega
        have hsub2 : r - (r - 2) = 2 := by omega
        have hsum_eq : ∑ x ∈ Finset.range (r - 2), X ^ x * (-1 : ℝ[X]) ^ (r - x) * ↑(r.choose x) =
            ∑ i ∈ Finset.range (r - 2), C (((-1 : ℝ) ^ (r - i) * (r.choose i : ℕ) : ℝ)) * X ^ i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_mul, map_pow, map_neg, map_one, C_eq_natCast]; ring
        simp only [hr2, hr1, hsub0, hsub1, hsub2, hcr0, hcr1, pow_zero, pow_one, neg_sq, one_pow,
          mul_one, mul_neg_one, Nat.cast_one, ← C_eq_natCast]
        rw [hsum_eq, hcr2]; ring
      let Rp : ℝ[X] := ∑ i ∈ Finset.range (r - 2), C ((r.choose i : ℕ) : ℝ) * X ^ i
      let Rm : ℝ[X] := ∑ i ∈ Finset.range (r - 2), C (((-1 : ℝ) ^ (r - i) * (r.choose i : ℕ) : ℝ)) * X ^ i
      have hRp_deg : Rp.degree < ((r - 2 : ℕ) : WithBot ℕ) := by
        refine (degree_sum_le _ _).trans_lt ?_
        rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
        intro i hi
        rw [Finset.mem_range] at hi
        exact (degree_C_mul_X_pow_le i _).trans_lt (WithBot.coe_lt_coe.mpr hi)
      have hRm_deg : Rm.degree < ((r - 2 : ℕ) : WithBot ℕ) := by
        refine (degree_sum_le _ _).trans_lt ?_
        rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
        intro i hi
        rw [Finset.mem_range] at hi
        exact (degree_C_mul_X_pow_le i _).trans_lt (WithBot.coe_lt_coe.mpr hi)
      have hX2_mul : ∀ Q : ℝ[X], Q.degree < ((r - 2 : ℕ) : WithBot ℕ) →
          ((C ((twoJ : ℝ) / 2 * ((twoJ : ℝ) / 2 + 1)) - X ^ 2 - X) * Q).degree < (r : WithBot ℕ) ∧
          ((C ((twoJ : ℝ) / 2 * ((twoJ : ℝ) / 2 + 1)) - X ^ 2 + X) * Q).degree < (r : WithBot ℕ) := by
        intro Q hQ
        have hd1 : (C ((twoJ : ℝ) / 2 * ((twoJ : ℝ) / 2 + 1)) - X ^ 2 - X).degree ≤ (2 : WithBot ℕ) := by
          refine (degree_sub_le _ _).trans (max_le ((degree_sub_le _ _).trans
            (max_le (degree_C_le.trans (by decide)) (by rw [degree_X_pow]))) (by rw [degree_X]; decide))
        have hd2 : (C ((twoJ : ℝ) / 2 * ((twoJ : ℝ) / 2 + 1)) - X ^ 2 + X).degree ≤ (2 : WithBot ℕ) := by
          refine (degree_add_le _ _).trans (max_le ((degree_sub_le _ _).trans
            (max_le (degree_C_le.trans (by decide)) (by rw [degree_X_pow]))) (by rw [degree_X]; decide))
        have hlt2 : (2 : WithBot ℕ) + ((r - 2 : ℕ) : WithBot ℕ) = (r : WithBot ℕ) := by
          rw [← WithBot.coe_add]; congr 1; omega
        constructor
        · calc _ ≤ (C ((twoJ : ℝ) / 2 * ((twoJ : ℝ) / 2 + 1)) - X ^ 2 - X).degree + Q.degree := degree_mul_le _ _
            _ < (2 : WithBot ℕ) + ((r - 2 : ℕ) : WithBot ℕ) := WithBot.add_lt_add_of_le_of_lt (by simp) hd1 hQ
            _ = (r : WithBot ℕ) := hlt2
        · calc _ ≤ (C ((twoJ : ℝ) / 2 * ((twoJ : ℝ) / 2 + 1)) - X ^ 2 + X).degree + Q.degree := degree_mul_le _ _
            _ < (2 : WithBot ℕ) + ((r - 2 : ℕ) : WithBot ℕ) := WithBot.add_lt_add_of_le_of_lt (by simp) hd2 hQ
            _ = (r : WithBot ℕ) := hlt2
      unfold sturmPoly
      simp only [Polynomial.pow_comp, Polynomial.X_comp]
      rw [hplus, hminus]
      have hpow_r1 : X * X ^ (r - 1) = (X : ℝ[X]) ^ r := by
        rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ r)]
      have hpow_r2 : X ^ 2 * X ^ (r - 2) = (X : ℝ[X]) ^ r := by
        rw [← pow_add, show 2 + (r - 2) = r by omega]
      have hC_comb : C ((r : ℝ) * ((r : ℝ) + 1)) =
          C ((r : ℝ) * ((r : ℝ) - 1) / 2) + C ((r : ℝ) * ((r : ℝ) - 1) / 2) + C (r : ℝ) + C (r : ℝ) := by
        rw [← map_add, ← map_add, ← map_add]; congr 1; ring
      set j : ℝ := (twoJ : ℝ) / 2
      have hident :
          (C (j * (j + 1)) - X ^ 2 - X) *
            (X ^ r - (X ^ r + C (r : ℝ) * X ^ (r - 1) + C ((r : ℝ) * ((r : ℝ) - 1) / 2) * X ^ (r - 2) + Rp)) +
          (C (j * (j + 1)) - X ^ 2 + X) *
            (X ^ r - (X ^ r - C (r : ℝ) * X ^ (r - 1) + C ((r : ℝ) * ((r : ℝ) - 1) / 2) * X ^ (r - 2) + Rm)) -
          C ((r : ℝ) * ((r : ℝ) + 1)) * X ^ r =
          (-(C (j * (j + 1)) - X ^ 2 - X) * Rp - (C (j * (j + 1)) - X ^ 2 + X) * Rm) -
          C (2 * j * (j + 1) * ((r : ℝ) * ((r : ℝ) - 1) / 2)) * X ^ (r - 2) := by
        have hC2 : C (2 * j * (j + 1) * ((r : ℝ) * ((r : ℝ) - 1) / 2)) =
            2 * C (j * (j + 1)) * C ((r : ℝ) * ((r : ℝ) - 1) / 2) := by
          rw [← map_ofNat, ← map_mul, ← map_mul]; congr 1; ring
        rw [hC2, hC_comb]
        linear_combination
          (2 * C (r : ℝ)) * hpow_r1 + (2 * C ((r : ℝ) * ((r : ℝ) - 1) / 2)) * hpow_r2
      rw [hident]
      have hterm1 : (-(C (j * (j + 1)) - X ^ 2 - X) * Rp).degree < (r : WithBot ℕ) := by
        rw [neg_mul, degree_neg]; exact (hX2_mul Rp hRp_deg).1
      have hterm2 : ((C (j * (j + 1)) - X ^ 2 + X) * Rm).degree < (r : WithBot ℕ) :=
        (hX2_mul Rm hRm_deg).2
      have hterm3 : (C (2 * j * (j + 1) * ((r : ℝ) * ((r : ℝ) - 1) / 2)) * X ^ (r - 2)).degree < (r : WithBot ℕ) :=
        (degree_C_mul_X_pow_le (r - 2) _).trans_lt (WithBot.coe_lt_coe.mpr (by omega))
      exact (degree_sub_le _ _).trans_lt (max_lt ((degree_sub_le _ _).trans_lt (max_lt hterm1 hterm2)) hterm3)

/-- `adCasimir` acts on diagonal polynomial operators `p(J_z)` by `(sturmPoly twoJ p)(J_z)`. -/
lemma adCasimir_evalRealPolyOp_Jz (twoJ : ℕ) (p : ℝ[X]) :
    adCasimir (evalRealPolyOp p (spinJz twoJ)) = evalRealPolyOp (sturmPoly twoJ p) (spinJz twoJ) := by
  have hdiag : evalRealPolyOp p (spinJz twoJ) = Matrix.diagonal (fun k ↦ ((p.eval (spinM twoJ k) : ℝ) : ℂ)) :=
    evalRealPolyOp_diagonal p (spinM twoJ)
  have hdiag2 : evalRealPolyOp (sturmPoly twoJ p) (spinJz twoJ) =
      Matrix.diagonal (fun k ↦ (((sturmPoly twoJ p).eval (spinM twoJ k) : ℝ) : ℂ)) :=
    evalRealPolyOp_diagonal (sturmPoly twoJ p) (spinM twoJ)
  rw [hdiag, hdiag2]
  set d : Fin (twoJ + 1) → ℂ := fun k ↦ ((p.eval (spinM twoJ k) : ℝ) : ℂ)
  unfold adCasimir
  have hz0 : adOp (spinJz twoJ) (Matrix.diagonal d) = 0 := by
    ext r c; unfold adOp spinJz
    simp [Matrix.diagonal_mul_diagonal, mul_comm]
  rw [hz0, adOp_zero, add_zero, ad_Jx_sq_add_Jy_sq]
  have hJp_diag : ∀ r c : Fin (twoJ + 1),
      adOp (spinJp twoJ) (Matrix.diagonal d) r c =
        spinJp twoJ r c * (d c - d r) := fun r c ↦ by
    unfold adOp
    simp [Matrix.mul_diagonal, Matrix.diagonal_mul]; ring
  have hJp_Jm_eq : ∀ r c : Fin (twoJ + 1),
      adOp (spinJm twoJ) (adOp (spinJp twoJ) (Matrix.diagonal d)) r c =
        if r = c then
          (if h : r.val < twoJ then
            (((twoJ - r.val) * (r.val + 1) : ℕ) : ℂ) * (d r - d ⟨r.val + 1, by omega⟩)
          else 0) +
          (if h : 0 < r.val then
            (((twoJ - (r.val - 1)) * r.val : ℕ) : ℂ) * (d r - d ⟨r.val - 1, by omega⟩)
          else 0)
        else 0 := by
    intro r c
    unfold adOp
    simp only [Matrix.sub_apply, Matrix.mul_apply, hJp_diag]
    have hsum1 : ∑ k : Fin (twoJ + 1), spinJm twoJ r k * (spinJp twoJ k c * (d c - d k)) =
        if r = c then
          if h : r.val < twoJ then
            (((twoJ - r.val) * (r.val + 1) : ℕ) : ℂ) * (d r - d ⟨r.val + 1, by omega⟩)
          else 0
        else 0 := by
      by_cases hlt : r.val < twoJ
      · let r1 : Fin (twoJ + 1) := ⟨r.val + 1, by omega⟩
        rw [Finset.sum_eq_single r1]
        · unfold spinJm spinJp
          simp only [Matrix.conjTranspose_apply, Matrix.of_apply, r1, if_pos rfl, star_ofReal]
          by_cases hrc : r = c
          · subst hrc
            rw [if_pos rfl, if_pos hlt, if_pos rfl]
            have hsq : (Real.sqrt (((twoJ - r.val) * (r.val + 1) : ℕ) : ℝ) : ℂ) *
                (Real.sqrt (((twoJ - r.val) * (r.val + 1) : ℕ) : ℝ) : ℂ) =
                (((twoJ - r.val) * (r.val + 1) : ℕ) : ℂ) := by
              rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
            rw [← mul_assoc, hsq]
          · have hne : r.val + 1 ≠ c.val + 1 := fun h ↦ hrc (Fin.ext (by omega))
            rw [if_neg hrc, if_neg hne, zero_mul, mul_zero]
        · intro k _ hk
          unfold spinJm spinJp
          simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
          have hne : k.val ≠ r.val + 1 := fun h ↦ hk (Fin.ext h)
          rw [if_neg hne, star_zero, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have h0 : ∀ k : Fin (twoJ + 1), spinJm twoJ r k = 0 := fun k ↦ by
          unfold spinJm spinJp; simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
          rw [if_neg (by omega), star_zero]
        simp [h0, hlt]
    have hsum2 : ∑ k : Fin (twoJ + 1), spinJp twoJ r k * (d k - d r) * spinJm twoJ k c =
        if r = c then
          if h : 0 < r.val then
            -((((twoJ - (r.val - 1)) * r.val : ℕ) : ℂ) * (d r - d ⟨r.val - 1, by omega⟩))
          else 0
        else 0 := by
      by_cases hpos : 0 < r.val
      · let r0 : Fin (twoJ + 1) := ⟨r.val - 1, by omega⟩
        rw [Finset.sum_eq_single r0]
        · unfold spinJm spinJp
          simp only [Matrix.conjTranspose_apply, Matrix.of_apply, r0,
            show r.val = r.val - 1 + 1 by omega, if_pos rfl, star_ofReal]
          by_cases hrc : r = c
          · subst hrc
            rw [if_pos rfl, if_pos hpos, if_pos (by omega : r.val = r.val - 1 + 1)]
            have hsq : (Real.sqrt (((twoJ - (r.val - 1)) * (r.val - 1 + 1) : ℕ) : ℝ) : ℂ) *
                (Real.sqrt (((twoJ - (r.val - 1)) * (r.val - 1 + 1) : ℕ) : ℝ) : ℂ) =
                (((twoJ - (r.val - 1)) * r.val : ℕ) : ℂ) := by
              rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast,
                Nat.sub_add_cancel hpos]
            calc _ = ((Real.sqrt (((twoJ - (r.val - 1)) * (r.val - 1 + 1) : ℕ) : ℝ) : ℂ) *
                      (Real.sqrt (((twoJ - (r.val - 1)) * (r.val - 1 + 1) : ℕ) : ℝ) : ℂ)) *
                      (d ⟨r.val - 1, by omega⟩ - d r) := by ring
              _ = (((twoJ - (r.val - 1)) * r.val : ℕ) : ℂ) * (d ⟨r.val - 1, by omega⟩ - d r) := by rw [hsq]
              _ = -((((twoJ - (r.val - 1)) * r.val : ℕ) : ℂ) * (d r - d ⟨r.val - 1, by omega⟩)) := by ring
          · have hne : r.val ≠ c.val := fun h ↦ hrc (Fin.ext h)
            rw [if_neg hrc, if_neg (by omega : r.val - 1 + 1 ≠ c.val + 1)]
            simp
        · intro k _ hk
          unfold spinJp; simp only [Matrix.of_apply]
          have hne : r.val ≠ k.val + 1 := fun h ↦ hk (Fin.ext (by omega))
          rw [if_neg hne, zero_mul, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have h0 : ∀ k : Fin (twoJ + 1), spinJp twoJ r k = 0 := fun k ↦ by
          unfold spinJp; simp only [Matrix.of_apply]
          rw [if_neg (by omega)]
        simp [h0, hpos]
    rw [hsum1, hsum2]
    split_ifs <;> ring
  have hJm_Jp_eq : ∀ r c : Fin (twoJ + 1),
      adOp (spinJp twoJ) (adOp (spinJm twoJ) (Matrix.diagonal d)) r c =
        adOp (spinJm twoJ) (adOp (spinJp twoJ) (Matrix.diagonal d)) r c := by
    intro r c
    have hjac : adOp (spinJp twoJ) (adOp (spinJm twoJ) (Matrix.diagonal d)) -
        adOp (spinJm twoJ) (adOp (spinJp twoJ) (Matrix.diagonal d)) =
        adOp (spinJp twoJ * spinJm twoJ - spinJm twoJ * spinJp twoJ) (Matrix.diagonal d) := by
      unfold adOp; noncomm_ring
    have hcomm : spinJp twoJ * spinJm twoJ - spinJm twoJ * spinJp twoJ = (2 : ℂ) • spinJz twoJ :=
      comm_spinJp_spinJm twoJ
    rw [hcomm] at hjac
    have h0 : adOp ((2 : ℂ) • spinJz twoJ) (Matrix.diagonal d) = 0 := by
      unfold adOp; rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub]
      change (2 : ℂ) • adOp (spinJz twoJ) (Matrix.diagonal d) = 0
      rw [hz0, smul_zero]
    rw [h0] at hjac
    have := congr_fun (congr_fun (sub_eq_zero.mp hjac) r) c
    exact this
  ext r c
  simp only [Matrix.smul_apply, Matrix.add_apply, hJm_Jp_eq, hJp_Jm_eq, Matrix.diagonal_apply, smul_eq_mul]
  by_cases hrc : r = c
  · subst hrc
    rw [if_pos rfl, if_pos rfl]
    have hhalf : (1 / 2 : ℂ) * ((if h : r.val < twoJ then
          (((twoJ - r.val) * (r.val + 1) : ℕ) : ℂ) * (d r - d ⟨r.val + 1, by omega⟩)
        else 0) +
        (if h : 0 < r.val then
          (((twoJ - (r.val - 1)) * r.val : ℕ) : ℂ) * (d r - d ⟨r.val - 1, by omega⟩)
        else 0) +
        ((if h : r.val < twoJ then
          (((twoJ - r.val) * (r.val + 1) : ℕ) : ℂ) * (d r - d ⟨r.val + 1, by omega⟩)
        else 0) +
        (if h : 0 < r.val then
          (((twoJ - (r.val - 1)) * r.val : ℕ) : ℂ) * (d r - d ⟨r.val - 1, by omega⟩)
        else 0))) =
        (if h : r.val < twoJ then
          (((twoJ - r.val) * (r.val + 1) : ℕ) : ℂ) * (d r - d ⟨r.val + 1, by omega⟩)
        else 0) +
        (if h : 0 < r.val then
          (((twoJ - (r.val - 1)) * r.val : ℕ) : ℂ) * (d r - d ⟨r.val - 1, by omega⟩)
        else 0) := by ring
    rw [hhalf]
    unfold sturmPoly
    simp only [eval_add, eval_mul, eval_sub, eval_C, eval_pow, eval_X, eval_comp, eval_one,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub]
    have hterm1 : (if h : r.val < twoJ then
        (((twoJ - r.val) * (r.val + 1) : ℕ) : ℂ) * (d r - d ⟨r.val + 1, by omega⟩) else 0) =
        ((((twoJ : ℝ) / 2 * ((twoJ : ℝ) / 2 + 1) - spinM twoJ r ^ 2 - spinM twoJ r) : ℝ) : ℂ) *
          ((p.eval (spinM twoJ r) : ℂ) - (p.eval (spinM twoJ r + 1) : ℂ)) := by
      have hc_eq : ((twoJ : ℝ) / 2 * ((twoJ : ℝ) / 2 + 1) - spinM twoJ r ^ 2 - spinM twoJ r) =
          ((twoJ : ℝ) - (r.val : ℝ)) * ((r.val : ℝ) + 1) := by
        unfold spinM; ring
      split_ifs with hlt
      · have hm1 : spinM twoJ ⟨r.val + 1, by omega⟩ = spinM twoJ r + 1 := by
          unfold spinM; push_cast; ring
        rw [hc_eq]
        dsimp [d]; rw [hm1]
        have hsub : ((twoJ - r.val : ℕ) : ℝ) = (twoJ : ℝ) - (r.val : ℝ) := Nat.cast_sub (by omega)
        push_cast; rw [hsub]; push_cast; ring
      · have hreq : r.val = twoJ := by omega
        rw [hc_eq, hreq]; simp
    have hterm2 : (if h : 0 < r.val then
        (((twoJ - (r.val - 1)) * r.val : ℕ) : ℂ) * (d r - d ⟨r.val - 1, by omega⟩) else 0) =
        ((((twoJ : ℝ) / 2 * ((twoJ : ℝ) / 2 + 1) - spinM twoJ r ^ 2 + spinM twoJ r) : ℝ) : ℂ) *
          ((p.eval (spinM twoJ r) : ℂ) - (p.eval (spinM twoJ r - 1) : ℂ)) := by
      have hc_eq : ((twoJ : ℝ) / 2 * ((twoJ : ℝ) / 2 + 1) - spinM twoJ r ^ 2 + spinM twoJ r) =
          ((twoJ : ℝ) - (r.val : ℝ) + 1) * (r.val : ℝ) := by
        unfold spinM; ring
      split_ifs with hpos
      · have hm0 : spinM twoJ ⟨r.val - 1, by omega⟩ = spinM twoJ r - 1 := by
          unfold spinM; rw [Nat.cast_sub hpos, Nat.cast_one]; ring
        rw [hc_eq]
        dsimp [d]; rw [hm0]
        have hsub : ((twoJ - (r.val - 1) : ℕ) : ℝ) = (twoJ : ℝ) - (r.val : ℝ) + 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub hpos, Nat.cast_one]; ring
        push_cast; rw [hsub]; push_cast; ring
      · have hr0 : r.val = 0 := by omega
        rw [hc_eq, hr0]; simp
    rw [hterm1, hterm2]; push_cast; ring
  · rw [if_neg hrc, if_neg hrc]; simp

/-- Every discrete Chebyshev operator `q_l(J_z)` is an eigenvector of `adCasimir` with
eigenvalue `l(l + 1)`. -/
lemma adCasimir_discPoly_Jz (twoJ : ℕ) (l : Fin (twoJ + 1)) :
    adCasimir (evalRealPolyOp (discPoly twoJ l) (spinJz twoJ)) =
      (((l.val : ℝ) * ((l.val : ℝ) + 1) : ℝ) : ℂ) •
        evalRealPolyOp (discPoly twoJ l) (spinJz twoJ) := by
  have hdeg_le : (sturmPoly twoJ (discPoly twoJ l)).natDegree ≤ l.val := by
    have hpoly : ∀ (k : ℕ) (p : ℝ[X]), p.natDegree ≤ k → (sturmPoly twoJ p).natDegree ≤ k := by
      intro k p hp
      rw [p.as_sum_range_C_mul_X_pow]
      have hsum : sturmPoly twoJ (∑ i ∈ Finset.range (p.natDegree + 1), C (p.coeff i) * X ^ i) =
          ∑ i ∈ Finset.range (p.natDegree + 1), C (p.coeff i) * sturmPoly twoJ (X ^ i) := by
        induction (Finset.range (p.natDegree + 1)) using Finset.induction_on with
        | empty => simp [sturmPoly]
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, sturmPoly_add, sturmPoly_smul, ih]
      rw [hsum]
      refine (natDegree_sum_le _ _).trans (Finset.sup_le fun i hi ↦ ?_)
      rw [Finset.mem_range] at hi
      have hlt := sturmPoly_X_pow_sub_degree_lt twoJ i
      have hst_deg : (sturmPoly twoJ (X ^ i)).natDegree ≤ i := by
        have h1 : sturmPoly twoJ (X ^ i) =
            (sturmPoly twoJ (X ^ i) - C ((i : ℝ) * ((i : ℝ) + 1)) * X ^ i) +
              C ((i : ℝ) * ((i : ℝ) + 1)) * X ^ i := by ring
        rw [h1]
        refine (natDegree_add_le _ _).trans (max_le ?_ (natDegree_C_mul_X_pow_le _ _))
        exact Nat.le_of_lt_succ (natDegree_lt_iff_degree_lt (by omega) |>.mpr
          (hlt.trans (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self i))))
      calc (C (p.coeff i) * sturmPoly twoJ (X ^ i)).natDegree
          ≤ (sturmPoly twoJ (X ^ i)).natDegree := natDegree_C_mul_le _ _
        _ ≤ i := hst_deg
        _ ≤ k := by omega
    exact hpoly l.val (discPoly twoJ l) (discPoly_natDegree twoJ l).le
  have hexp := discPoly_span_of_deg_le (Nat.le_of_lt_succ l.isLt)
    (sturmPoly twoJ (discPoly twoJ l)) hdeg_le
  have horth_lt : ∀ i : Fin (twoJ + 1), i.val < l.val →
      discIP twoJ (sturmPoly twoJ (discPoly twoJ l)) (discPoly twoJ i) = 0 := by
    intro i hi
    have hsym : ((discIP twoJ (sturmPoly twoJ (discPoly twoJ l)) (discPoly twoJ i) : ℝ) : ℂ) =
        ((discIP twoJ (discPoly twoJ l) (sturmPoly twoJ (discPoly twoJ i)) : ℝ) : ℂ) := by
      have h1 : ((discIP twoJ (sturmPoly twoJ (discPoly twoJ l)) (discPoly twoJ i) : ℝ) : ℂ) =
          ((adCasimir (evalRealPolyOp (discPoly twoJ l) (spinJz twoJ)))ᴴ *
            evalRealPolyOp (discPoly twoJ i) (spinJz twoJ)).trace := by
        rw [adCasimir_evalRealPolyOp_Jz,
          (evalRealPolyOp_isHermitian _ (spinJz_isHermitian twoJ)).eq,
          evalRealPolyOp_diagonal, evalRealPolyOp_diagonal, Matrix.diagonal_mul_diagonal,
          Matrix.trace_diagonal]
        unfold discIP; push_cast; rfl
      have h2 : ((discIP twoJ (discPoly twoJ l) (sturmPoly twoJ (discPoly twoJ i)) : ℝ) : ℂ) =
          ((evalRealPolyOp (discPoly twoJ l) (spinJz twoJ))ᴴ *
            adCasimir (evalRealPolyOp (discPoly twoJ i) (spinJz twoJ))).trace := by
        rw [adCasimir_evalRealPolyOp_Jz,
          (evalRealPolyOp_isHermitian _ (spinJz_isHermitian twoJ)).eq,
          evalRealPolyOp_diagonal, evalRealPolyOp_diagonal, Matrix.diagonal_mul_diagonal,
          Matrix.trace_diagonal]
        unfold discIP; push_cast; rfl
      rw [h1, h2, trace_conjTranspose_adCasimir]
    have hsymR : discIP twoJ (sturmPoly twoJ (discPoly twoJ l)) (discPoly twoJ i) =
        discIP twoJ (discPoly twoJ l) (sturmPoly twoJ (discPoly twoJ i)) :=
      Complex.ofReal_injective hsym
    rw [hsymR, discIP_comm]
    have hi_deg : (sturmPoly twoJ (discPoly twoJ i)).natDegree ≤ i.val := by
      have hpoly : ∀ (k : ℕ) (p : ℝ[X]), p.natDegree ≤ k → (sturmPoly twoJ p).natDegree ≤ k := by
        intro k p hp
        rw [p.as_sum_range_C_mul_X_pow]
        have hsum : sturmPoly twoJ (∑ m ∈ Finset.range (p.natDegree + 1), C (p.coeff m) * X ^ m) =
            ∑ m ∈ Finset.range (p.natDegree + 1), C (p.coeff m) * sturmPoly twoJ (X ^ m) := by
          induction (Finset.range (p.natDegree + 1)) using Finset.induction_on with
          | empty => simp [sturmPoly]
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, sturmPoly_add, sturmPoly_smul, ih]
        rw [hsum]
        refine (natDegree_sum_le _ _).trans (Finset.sup_le fun m hm ↦ ?_)
        rw [Finset.mem_range] at hm
        have hlt := sturmPoly_X_pow_sub_degree_lt twoJ m
        have hst_deg : (sturmPoly twoJ (X ^ m)).natDegree ≤ m := by
          have h1 : sturmPoly twoJ (X ^ m) =
              (sturmPoly twoJ (X ^ m) - C ((m : ℝ) * ((m : ℝ) + 1)) * X ^ m) +
                C ((m : ℝ) * ((m : ℝ) + 1)) * X ^ m := by ring
          rw [h1]
          refine (natDegree_add_le _ _).trans (max_le ?_ (natDegree_C_mul_X_pow_le _ _))
          exact Nat.le_of_lt_succ (natDegree_lt_iff_degree_lt (by omega) |>.mpr
            (hlt.trans (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self m))))
        calc (C (p.coeff m) * sturmPoly twoJ (X ^ m)).natDegree
            ≤ (sturmPoly twoJ (X ^ m)).natDegree := natDegree_C_mul_le _ _
          _ ≤ m := hst_deg
          _ ≤ k := by omega
      exact hpoly i.val (discPoly twoJ i) (discPoly_natDegree twoJ i).le
    rw [discPoly_span_of_deg_le (Nat.le_of_lt_succ i.isLt) (sturmPoly twoJ (discPoly twoJ i)) hi_deg,
      discIP_sum_left]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    split_ifs with hki
    · rw [discIP_smul_left, discPoly_orthonormal twoJ k l, if_neg (fun h ↦ by subst h; omega), mul_zero]
    · simp [discIP]
  have hsingle : sturmPoly twoJ (discPoly twoJ l) =
      C (discIP twoJ (sturmPoly twoJ (discPoly twoJ l)) (discPoly twoJ l)) * discPoly twoJ l := by
    rw [hexp, Finset.sum_eq_single l]
    · rw [if_pos le_rfl]
    · intro k _ hkl
      by_cases hkl' : k.val ≤ l.val
      · have hlt : k.val < l.val := lt_of_le_of_ne hkl' (fun h ↦ hkl (Fin.ext h))
        rw [if_pos hkl', horth_lt k hlt, map_zero, zero_mul]
      · rw [if_neg hkl']
    · intro h; exact absurd (Finset.mem_univ _) h
  have hc_eq : discIP twoJ (sturmPoly twoJ (discPoly twoJ l)) (discPoly twoJ l) =
      (l.val : ℝ) * ((l.val : ℝ) + 1) := by
    set q := discPoly twoJ l
    have hq_deg : q.natDegree = l.val := discPoly_natDegree twoJ l
    have hq_lc_pos : 0 < q.leadingCoeff := discPoly_leadingCoeff_pos twoJ l
    have hq_split : q = C q.leadingCoeff * X ^ l.val + (q - C q.leadingCoeff * X ^ l.val) := by ring
    set r := q - C q.leadingCoeff * X ^ l.val
    have hr_deg : r.degree < (l.val : WithBot ℕ) := by
      cases hl : l.val with
      | zero =>
        have hq0 : q = C q.leadingCoeff := by
          rw [leadingCoeff, hq_deg, hl]; exact eq_C_of_natDegree_eq_zero (by rw [hq_deg, hl])
        have hr0 : r = 0 := by dsimp [r]; rw [hq0, pow_zero, mul_one, sub_self]
        rw [hr0, degree_zero]; exact WithBot.bot_lt_coe 0
      | succ m =>
        have hr_le : r.natDegree ≤ m := by
          refine natDegree_le_iff_coeff_eq_zero.mpr fun d hd ↦ ?_
          by_cases hdeq : d = m + 1
          · subst hdeq
            simp only [r, coeff_sub, coeff_C_mul_X_pow, if_pos rfl, leadingCoeff, hq_deg, hl, sub_self]
          · have hgt : l.val < d := by omega
            simp only [r, coeff_sub, coeff_C_mul_X_pow, if_neg (by omega : d ≠ m + 1),
              coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < d), sub_self]
        by_cases hr0 : r = 0
        · rw [hr0, degree_zero]; exact WithBot.bot_lt_coe _
        · rw [degree_eq_natDegree hr0]; exact WithBot.coe_lt_coe.mpr (by omega)
    have hst_r_deg : (sturmPoly twoJ r).degree < (l.val : WithBot ℕ) := by
      by_cases hr0 : r = 0
      · rw [hr0]; simp [sturmPoly]; exact WithBot.bot_lt_coe _
      · have hr_nat : r.natDegree < l.val := by
          rw [degree_eq_natDegree hr0] at hr_deg; exact WithBot.coe_lt_coe.mp hr_deg
        have hst_nat : (sturmPoly twoJ r).natDegree ≤ r.natDegree := by
          rw [r.as_sum_range_C_mul_X_pow]
          have hsum : sturmPoly twoJ (∑ i ∈ Finset.range (r.natDegree + 1), C (r.coeff i) * X ^ i) =
              ∑ i ∈ Finset.range (r.natDegree + 1), C (r.coeff i) * sturmPoly twoJ (X ^ i) := by
            induction (Finset.range (r.natDegree + 1)) using Finset.induction_on with
            | empty => simp [sturmPoly]
            | insert a s ha ih =>
              rw [Finset.sum_insert ha, Finset.sum_insert ha, sturmPoly_add, sturmPoly_smul, ih]
          rw [hsum]
          refine (natDegree_sum_le _ _).trans (Finset.sup_le fun i hi ↦ ?_)
          rw [Finset.mem_range] at hi
          have hlt := sturmPoly_X_pow_sub_degree_lt twoJ i
          have hst_deg : (sturmPoly twoJ (X ^ i)).natDegree ≤ i := by
            have h1 : sturmPoly twoJ (X ^ i) =
                (sturmPoly twoJ (X ^ i) - C ((i : ℝ) * ((i : ℝ) + 1)) * X ^ i) +
                  C ((i : ℝ) * ((i : ℝ) + 1)) * X ^ i := by ring
            rw [h1]
            refine (natDegree_add_le _ _).trans (max_le ?_ (natDegree_C_mul_X_pow_le _ _))
            exact Nat.le_of_lt_succ (natDegree_lt_iff_degree_lt (by omega) |>.mpr
              (hlt.trans (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self i))))
          calc (C (r.coeff i) * sturmPoly twoJ (X ^ i)).natDegree
              ≤ (sturmPoly twoJ (X ^ i)).natDegree := natDegree_C_mul_le _ _
            _ ≤ i := hst_deg
            _ ≤ r.natDegree := by omega
        by_cases hs0 : sturmPoly twoJ r = 0
        · rw [hs0, degree_zero]; exact WithBot.bot_lt_coe _
        · rw [degree_eq_natDegree hs0]; exact WithBot.coe_lt_coe.mpr (hst_nat.trans_lt hr_nat)
    have hcoeff_l : (sturmPoly twoJ q).coeff l.val =
        ((l.val : ℝ) * ((l.val : ℝ) + 1)) * q.leadingCoeff := by
      conv_lhs => rw [hq_split, sturmPoly_add, sturmPoly_smul]
      rw [coeff_add, coeff_C_mul]
      have hr0 : (sturmPoly twoJ r).coeff l.val = 0 := coeff_eq_zero_of_degree_lt hst_r_deg
      have hX_coeff : (sturmPoly twoJ (X ^ l.val)).coeff l.val = (l.val : ℝ) * ((l.val : ℝ) + 1) := by
        have h0 := coeff_eq_zero_of_degree_lt (sturmPoly_X_pow_sub_degree_lt twoJ l.val)
        rw [coeff_sub, coeff_C_mul_X_pow, if_pos rfl] at h0
        linarith
      rw [hr0, hX_coeff, add_zero, mul_comm]
    have hcoeff_rhs := congr_arg (fun P : ℝ[X] ↦ P.coeff l.val) hsingle
    rw [coeff_C_mul, show q.coeff l.val = q.leadingCoeff by rw [leadingCoeff, hq_deg], hcoeff_l] at hcoeff_rhs
    exact mul_right_cancel₀ hq_lc_pos.ne' hcoeff_rhs.symm
  rw [adCasimir_evalRealPolyOp_Jz, hsingle, hc_eq]
  simp only [evalRealPolyOp, Polynomial.map_mul, Polynomial.map_C, map_mul, Polynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, one_mul]
  rfl

end Hudson
