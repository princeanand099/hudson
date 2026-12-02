/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import ChallengeDefs

/-!
# Locked Comparator Challenge Statements for *Hudson's Theorem on Compact Phase Spaces*

This file locks the exact formal theorem signatures for every theorem, lemma, proposition,
corollary, and concrete benchmark in *Hudson's Theorem on Compact Phase Spaces*
(Prince Anand, November 2026).

`sorry` placeholders are intentional ONLY in this file (the comparator challenge specification).
A valid solution in `comparator/Solution.lean` must prove every declaration below using only
the permitted Lean axioms `[propext, Quot.sound, Classical.choice]` with zero `sorry`s.
-/

open scoped Matrix BigOperators
open Hudson

namespace HudsonChallenge

/-- **Proposition 2.2 & Remark (Existence and Exhaustiveness of the `2^{2j}` SU(2)-Covariant
Self-Dual Kernels)** (Section 2.2, pp. 6–7): For every spin `j ∈ (1/2)ℕ` (`twoJ = 2j > 0`),
there exists an injective family of `2^{2j}` distinct `SU(2)`-covariant self-dual
Stratonovich–Weyl kernels `Δ_j^{(ϵ)} : S² → ℒ_sa(ℋ_j)` indexed by `ϵ ∈ {1} × {±1}^{2j}`,
each satisfying properties (i)–(v), and every continuous `SU(2)`-covariant Hermitian map
`Δ' : S² → ℒ_sa(ℋ_j)` with unit trace and traciality equals `Δ ε` for a unique `ε`.
Moreover, `spinHalfKernel (±1)` and `canonicalSpin1Kernel` satisfy `IsSphericalSWKernel`. -/
theorem proposition_2_2_sw_kernel_exists :
    (∀ (twoJ : ℕ), 0 < twoJ →
      ∃ Δ : SignVector twoJ → Sphere2 → SpinOp twoJ,
        Function.Injective Δ ∧
        (∀ ε, IsSphericalSWKernel twoJ (Δ ε)) ∧
        (∀ Δ' : Sphere2 → SpinOp twoJ,
          Continuous Δ' →
          (∀ n, (Δ' n).IsHermitian) →
          (∀ n, (Δ' n).trace = 1) →
          (∀ a θ n, spinRot twoJ a.1 θ * Δ' n * (spinRot twoJ a.1 θ)ᴴ = Δ' (rodriguesS2 a θ n)) →
          (∀ A B, sphereMuIntegralC twoJ (fun n => wignerFn Δ' A n * wignerFn Δ' B n) = (A * B).trace) →
          ∃! ε, Δ' = Δ ε)) ∧
    IsSphericalSWKernel 1 (spinHalfKernel 1) ∧
    IsSphericalSWKernel 1 (spinHalfKernel (-1)) ∧
    IsSphericalSWKernel 2 canonicalSpin1Kernel := by
  sorry

/-- **Lemma 3.1 (Zero-Locus Lemma for Complex Eigenfunctions — General Riemannian Form)**
(Section 3.1, p. 8): On any closed, connected, simply connected smooth Riemannian manifold
`(M, g)`, any nonzero smooth complex eigenfunction `f` of `Δ_M` with eigenvalue `-λ < 0`
vanishes at some point `p₀ ∈ M`. -/
theorem lemma_3_1_zero_locus_riemannian
    {M : Type*} [TopologicalSpace M] [MeasurableSpace M]
    (L : ClosedRiemannianLaplacian M)
    (f : M → ℂ) (lam : ℝ)
    (hf_smooth : L.isSmoothC f)
    (hf_nz : ∃ p, f p ≠ 0)
    (hlam : 0 < lam)
    (heig : ∀ p, L.laplacian f p + (lam : ℂ) * f p = 0) :
    ∃ p0 : M, f p0 = 0 := by
  sorry

/-- **Lemma 3.1 (Concrete S² Specialization for Spherical Harmonics)**
(Section 3.1 & Proposition 3.3, p. 8 & 11): Every nonzero complex homogeneous harmonic
polynomial `P ∈ ℂ[x, y, z]` of degree `j ≥ 1` vanishes at some point `n₀ ∈ S²`. -/
theorem lemma_3_1_zero_locus_sphere
    (j : ℕ) (hj : 1 ≤ j) (P : MvPolynomial (Fin 3) ℂ)
    (hhom : P.IsHomogeneous j)
    (hharm : mvLaplacian3 P = 0)
    (hnz : P ≠ 0) :
    ∃ n0 : Sphere2, MvPolynomial.eval (fun i => (n0.1 i : ℂ)) P = 0 := by
  sorry

/-- **Lemma 3.2 (Equatorial π-Rotation Average Identity)**
(Section 3.2, Eq. (3.3), p. 10): For every positive integer spin `j ∈ ℕ⁺`, every `n₀ ∈ S²`,
and every right-handed orthonormal basis `(e₁, e₂, n₀)` of `ℝ³`, the equatorial average
`(1/(2π)) ∫_0^{2π} e^{-iπ (cos φ e₁ + sin φ e₂) · J} dφ` equals `(-1)^j |j, 0; n₀⟩⟨j, 0; n₀|`. -/
theorem lemma_3_2_equatorial_pi_rotation_average
    (j : ℕ) (hj : 1 ≤ j) (e1 e2 : Vec3) (n0 : Sphere2)
    (honb : IsRightHandedONB e1 e2 n0.1)
    (P : SpinOp (2 * j)) (hP : IsDickeZeroProj j n0 P) :
    ∀ r c : Fin (2 * j + 1),
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          spinRot (2 * j) (Real.cos φ • e1 + Real.sin φ • e2) Real.pi r c =
      ((-1 : ℂ) ^ j) * P r c := by
  sorry

/-- **Proposition 3.3 (Universal π-Rotation Orthogonality in SU(2))**
(Section 3.2, Eq. (3.4), p. 11): For every `j ∈ (1/2)ℕ` (`twoJ = 2j > 0`) and every unit
vector `|ψ⟩ ∈ ℋ_j`, there exists `a₀ ∈ S²` such that `⟨ψ|e^{-iπ a₀ · J}|ψ⟩ = 0`. -/
theorem proposition_3_3_universal_pi_rotation_orthogonality
    (twoJ : ℕ) (htwoJ : 0 < twoJ)
    (ψ : SpinHilbert twoJ) (hψ : ‖ψ‖ = 1) :
    ∃ a0 : Sphere2, expectVal (spinPiRot twoJ a0) ψ = 0 := by
  sorry

/-- **Theorem 1.1 (Spherical Hudson Theorem)**
(Section 1, p. 2 & Section 4, p. 12): For every `j ∈ (1/2)ℕ` (`twoJ = 2j > 0`), every
`SU(2)`-covariant self-dual Stratonovich–Weyl kernel `Δ`, and every unit vector `|ψ⟩ ∈ ℋ_j`,
`min_{n ∈ S²} W_ψ(n) < 0`. -/
theorem theorem_1_1_spherical_hudson
    (twoJ : ℕ) (htwoJ : 0 < twoJ)
    (Δ : Sphere2 → SpinOp twoJ) (hΔ : IsSphericalSWKernel twoJ Δ)
    (ψ : SpinHilbert twoJ) (hψ : ‖ψ‖ = 1) :
    sInf (Set.range (wignerPureReal Δ ψ)) < 0 := by
  sorry

/-- **Example 4.1 (Qubit Wigner Function, Negative Cap, Minimum, and Integrated Negativity)**
(Section 4, p. 13): For `j = 1/2` (`twoJ = 1`) and either self-dual kernel `Δ_{1/2}^{(±)}`,
every pure qubit state `|ψ⟩ ∈ ℋ_{1/2}` has Bloch vector `r = ⟨ψ|2J|ψ⟩ ∈ S²` with
`W_ψ^{(±)}(n) = (1 ± √3 (n · r)) / 2`, negative cap `{n ∈ S² : ± (n · r) < -1/√3}`,
minimum `(1 - √3) / 2` attained at `n = ∓ r`, and integrated negativity `(2 - √3) / (2√3)`. -/
theorem example_4_1_qubit_wigner_negativity
    (s : ℝ) (hs : s = 1 ∨ s = -1)
    (ψ : SpinHilbert 1) (hψ : ‖ψ‖ = 1) :
    (∃ r : Sphere2,
      r.1 = mkVec3 (2 * (expectVal (spinJx 1) ψ).re)
                   (2 * (expectVal (spinJy 1) ψ).re)
                   (2 * (expectVal (spinJz 1) ψ).re) ∧
      (∀ n : Sphere2, wignerPureReal (spinHalfKernel s) ψ n =
        (1 + s * Real.sqrt 3 * dot3 n.1 r.1) / 2) ∧
      (∀ n : Sphere2, wignerPureReal (spinHalfKernel s) ψ n < 0 ↔
        s * dot3 n.1 r.1 < -(1 / Real.sqrt 3)) ∧
      (∃ nMin : Sphere2, nMin.1 = (-s) • r.1 ∧
        wignerPureReal (spinHalfKernel s) ψ nMin = (1 - Real.sqrt 3) / 2)) ∧
    sInf (Set.range (wignerPureReal (spinHalfKernel s) ψ)) = (1 - Real.sqrt 3) / 2 ∧
    wignerNegativity (spinHalfKernel s) ψ = (2 - Real.sqrt 3) / (2 * Real.sqrt 3) := by
  sorry

/-- **Example 4.1 (Spin-1 Coherent-State Wigner Function and Minimum)**
(Section 4, p. 13): For `j = 1` and the spin coherent state `|1, 1⟩ = dickeBasis 2 2` under
the canonical kernel `canonicalSpin1Kernel`:
`W_{|1,1⟩}(u, φ) = 1/3 + u/√2 + (√10/12)(3u² - 1)` for all `u ∈ [-1, 1], φ ∈ ℝ`, and its
global minimum on `S²` is `(10 - 4√10)/30 < 0`, attained at `u_* = -1/√5`. -/
theorem example_4_1_spin1_coherent_minimum :
    (∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ φ : ℝ,
      wignerPureReal canonicalSpin1Kernel (dickeBasis 2 2) (spherePtS2 u φ) =
        1 / 3 + u / Real.sqrt 2 + (Real.sqrt 10 / 12) * (3 * u ^ 2 - 1)) ∧
    (∀ n : Sphere2,
      (10 - 4 * Real.sqrt 10) / 30 ≤ wignerPureReal canonicalSpin1Kernel (dickeBasis 2 2) n) ∧
    (wignerPureReal canonicalSpin1Kernel (dickeBasis 2 2) (spherePtS2 (-1 / Real.sqrt 5) 0) =
      (10 - 4 * Real.sqrt 10) / 30) ∧
    (10 - 4 * Real.sqrt 10) / 30 < 0 := by
  sorry

/-- **Lemma 5.1 (Mahler Product Inequality for Trigonometric Polynomials)**
(Section 5.1, Eq. (5.1), p. 14): For trigonometric polynomials `q₁, q₂ : ℝ/(2πℤ) → ℂ` of
degree at most `N ∈ ℕ`, `‖q₁ q₂‖_{L∞(S¹)} ≥ 2^{-4N} ‖q₁‖_{L∞(S¹)} ‖q₂‖_{L∞(S¹)}`. -/
theorem lemma_5_1_mahler_product_inequality
    (N : ℕ) (q1 q2 : ℝ → ℂ)
    (hq1 : IsTrigPoly N q1) (hq2 : IsTrigPoly N q2) :
    sSup (Set.range fun t => ‖q1 t * q2 t‖) ≥
      (2 : ℝ) ^ (-(4 * (N : ℤ))) *
        sSup (Set.range fun t => ‖q1 t‖) *
        sSup (Set.range fun t => ‖q2 t‖) := by
  sorry

/-- **Lemma 5.2 (Spherical Nikolskii L∞–L¹ Inequality)**
(Section 5.1, Eq. (5.2), p. 15): For every `M ∈ ℕ` and every spherical polynomial
`P ∈ 𝒫_M(S²)`, `‖P‖_{L∞(S²)} ≤ (M + 1)² ∫_{S²} |P(n)| dΩ(n) / (4π)`. -/
theorem lemma_5_2_spherical_nikolskii_inequality
    (M : ℕ) (P : Sphere2 → ℂ) (hP : IsSphericalPoly M P) :
    sSup (Set.range fun n : Sphere2 => ‖P n‖) ≤
      ((M : ℝ) + 1) ^ 2 * sphereNormIntegral (fun n' => ‖P n'‖) := by
  sorry

/-- **Theorem 1.2 (Quantitative Wigner Negativity Bounds)**
(Section 1, Eqs. (1.2)–(1.3), p. 3 & Section 5.2, p. 16): For every `j ∈ (1/2)ℕ`
(`twoJ = 2j > 0`), every `SU(2)`-covariant self-dual Stratonovich–Weyl kernel `Δ`, and
every unit vector `|ψ⟩ ∈ ℋ_j`:
  (1) `𝒩(ψ) ≥ √(2j+1) / (4(4j+1)²) · 2^{-8j}`, and
  (2) `-min_{n ∈ S²} W_ψ(n) ≥ 1 / (4√(2j+1)(4j+1)²) · 2^{-8j}`. -/
theorem theorem_1_2_quantitative_wigner_negativity
    (twoJ : ℕ) (htwoJ : 0 < twoJ)
    (Δ : Sphere2 → SpinOp twoJ) (hΔ : IsSphericalSWKernel twoJ Δ)
    (ψ : SpinHilbert twoJ) (hψ : ‖ψ‖ = 1) :
    wignerNegativity Δ ψ ≥ negativityLB twoJ ∧
    -sInf (Set.range (wignerPureReal Δ ψ)) ≥ pointwiseNegLB twoJ := by
  sorry

/-- **Corollary 5.3 (Mixed-State Purity Threshold)**
(Section 5.2, Eq. (5.7), p. 17): For every `j ∈ (1/2)ℕ` (`twoJ = 2j > 0`), every
`SU(2)`-covariant self-dual Stratonovich–Weyl kernel `Δ`, and every density operator `ρ`
on `ℋ_j`:
  (a) if `λ_max(ρ) > 1 - ε_j`, then `min_{n ∈ S²} W_ρ(n) < 0`;
  (b) if `Tr(ρ²) > 1 - 2 ε_j (1 - ε_j)`, then `min_{n ∈ S²} W_ρ(n) < 0`. -/
theorem corollary_5_3_mixed_state_purity_threshold
    (twoJ : ℕ) (htwoJ : 0 < twoJ)
    (Δ : Sphere2 → SpinOp twoJ) (hΔ : IsSphericalSWKernel twoJ Δ)
    (ρ : SpinOp twoJ) (hρ : IsDensityOp ρ) :
    (maxEigenvalue ρ hρ > 1 - epsJ twoJ →
      sInf (Set.range (wignerMixedReal Δ ρ)) < 0) ∧
    (((ρ * ρ).trace).re > 1 - 2 * epsJ twoJ * (1 - epsJ twoJ) →
      sInf (Set.range (wignerMixedReal Δ ρ)) < 0) := by
  sorry

/-- **Lemma 6.1 (Spin-1 Normal Form and Wigner Function)**
(Section 6.1, Eqs. (6.1)–(6.4), p. 19):
  (a) Every unit vector `|ψ⟩ ∈ ℋ₁` is `SU(2)`-equivalent (up to global phase) to a unique
      `psiAlpha α` with `α ∈ [0, π/4]`.
  (b) For all `α ∈ [0, π/4]`, `u ∈ [-1, 1]`, and `φ ∈ ℝ`, the canonical Wigner function of
      `psiAlpha α` is `A_s(u) + B_s(u) cos(2φ)` with `s = sin(2α)`. -/
theorem lemma_6_1_spin1_normal_form :
    (∀ ψ : SpinHilbert 2, ‖ψ‖ = 1 →
      ∃! α : ℝ, α ∈ Set.Icc 0 (Real.pi / 4) ∧ IsSU2EquivSpin1 ψ (psiAlpha α)) ∧
    (∀ (α : ℝ), α ∈ Set.Icc 0 (Real.pi / 4) →
      ∀ (u : ℝ), u ∈ Set.Icc (-1 : ℝ) 1 → ∀ (φ : ℝ),
        wignerPureReal canonicalSpin1Kernel (psiAlpha α) (spherePtS2 u φ) =
          spin1A (Real.sin (2 * α)) u +
          spin1B (Real.sin (2 * α)) u * Real.cos (2 * φ)) := by
  sorry

/-- **Lemma 6.2 (Decomposition and Lower Bound for Φ)**
(Section 6.1, Eqs. (6.7)–(6.8), p. 21): For all `A ∈ ℝ` and `B ≥ 0`:
  (i) `Φ(A, B) = max(-A, 0) + Φ(|A|, B)`;
  (ii) `A ↦ Φ(A, B)` is convex on `ℝ` and `B ↦ Φ(A, B)` is nondecreasing on `[0, ∞)`;
  (iii) for `B > 0` and `x ∈ [0, B]`,
        `Φ(x, B) = (1/π)(√(B² - x²) - x arccos(x/B)) ≥ (B - x)² / (π B)`. -/
theorem lemma_6_2_azimuthal_functional :
    (∀ A B : ℝ, 0 ≤ B → phiAzimuthal A B = max (-A) 0 + phiAzimuthal |A| B) ∧
    (∀ B : ℝ, 0 ≤ B → ConvexOn ℝ Set.univ (fun A => phiAzimuthal A B)) ∧
    (∀ A : ℝ, MonotoneOn (fun B => phiAzimuthal A B) (Set.Ici 0)) ∧
    (∀ x B : ℝ, 0 < B → x ∈ Set.Icc 0 B →
      phiAzimuthal x B = (1 / Real.pi) * (Real.sqrt (B ^ 2 - x ^ 2) - x * Real.arccos (x / B)) ∧
      phiAzimuthal x B ≥ (B - x) ^ 2 / (Real.pi * B)) := by
  sorry

/-- **Theorem 1.3 (Spin-1 Coherent-State Minimality)**
(Section 1, Eq. (1.4), p. 3 & Section 6.2, p. 22): For `j = 1` under the canonical
Stratonovich–Weyl kernel `Δ₁`, every unit vector `|ψ⟩ ∈ ℋ₁` satisfies
`𝒩(ψ) ≥ (2/5) ((4 - √10)/3)^{3/2}`, with equality if and only if `|ψ⟩` is a spin coherent state. -/
theorem theorem_1_3_spin1_coherent_minimality
    (ψ : SpinHilbert 2) (hψ : ‖ψ‖ = 1) :
    wignerNegativity canonicalSpin1Kernel ψ ≥ spin1MinNegativity ∧
    (wignerNegativity canonicalSpin1Kernel ψ = spin1MinNegativity ↔ IsSpin1Coherent ψ) := by
  sorry

/-- **Lemma 7.1 (Casimir Eigenfunction on the Semisimple Cover)**
(Section 7.1, Eq. (7.1), p. 24–25): Let `G` be a compact connected Lie group and
`π : G → U(ℋ)` an irreducible unitary representation with `dim ℋ ≥ 2`, with semisimple
universal cover data `S` for `p : Gss → [G, G] ⊂ G`. Then:
  (i) the pullback `π̃ = π ∘ p` is an irreducible, nontrivial unitary representation of `Gss`;
  (ii) there exists a strictly positive constant `λ_π̃ > 0` such that for every unit vector
       `|ψ⟩ ∈ ℋ`, `f(h) := ⟨ψ|π̃(h)|ψ⟩` satisfies `f(1) = 1` and `Δ_{Gss} f + λ_π̃ f = 0`. -/
theorem lemma_7_1_casimir_eigenfunction
    {G Gss : Type*} [Group G] [TopologicalSpace G]
    [Group Gss] [TopologicalSpace Gss] [MeasurableSpace Gss]
    {d : ℕ} (hd : 2 ≤ d) (π : UnitaryRep G d)
    (S : SemisimpleCoverData G Gss d π) :
    (∀ U : Submodule ℂ (EuclideanSpace ℂ (Fin d)),
      (∀ (h : Gss) (v : EuclideanSpace ℂ (Fin d)),
        v ∈ U → WithLp.toLp 2 (fun r => ∑ c, π.toFun (S.p h) r c * v c) ∈ U) →
      U = ⊥ ∨ U = ⊤) ∧
    (∃ h : Gss, π.toFun (S.p h) ≠ 1) ∧
    (∃ lam : ℝ, 0 < lam ∧
      ∀ (ψ : EuclideanSpace ℂ (Fin d)), ‖ψ‖ = 1 →
        expectVal (π.toFun (S.p 1)) ψ = 1 ∧
        ∀ h : Gss,
          S.lap.laplacian (fun h' => expectVal (π.toFun (S.p h')) ψ) h +
            (lam : ℂ) * expectVal (π.toFun (S.p h)) ψ = 0) := by
  sorry

/-- **Theorem 1.4(a) (Universal Compact-Phase-Space Orthogonality)**
(Section 1, p. 3 & Section 7.2, p. 26): For every compact connected Lie group `G`, every
irreducible unitary representation `π : G → U(ℋ)` with `dim ℋ ≥ 2` (with semisimple cover
data `S`), and every unit vector `|ψ⟩ ∈ ℋ`, there exists `g ∈ [G, G]` such that
`⟨ψ|π(g)|ψ⟩ = 0`. -/
theorem theorem_1_4_universal_compact_hudson_a
    {G Gss : Type*} [Group G] [TopologicalSpace G]
    [Group Gss] [TopologicalSpace Gss] [MeasurableSpace Gss]
    {d : ℕ} (hd : 2 ≤ d) (π : UnitaryRep G d)
    (S : SemisimpleCoverData G Gss d π)
    (ψ : EuclideanSpace ℂ (Fin d)) (hψ : ‖ψ‖ = 1) :
    ∃ g : G, g ∈ commutator G ∧ expectVal (π.toFun g) ψ = 0 := by
  sorry

/-- **Theorem 1.4(b) (Universal Compact-Phase-Space Hudson Theorem)**
(Section 1, p. 3 & Section 7.2, p. 26): For every compact connected Lie group `G`, every
irreducible unitary representation `π : G → U(ℋ)` with `dim ℋ ≥ 2`, and every real-analytic
`G`-covariant self-dual Stratonovich–Weyl kernel `Δ` on a connected compact homogeneous
phase space `M = G/H`, every unit vector `|ψ⟩ ∈ ℋ` satisfies `min_{x ∈ M} W_ψ(x) < 0`. -/
theorem theorem_1_4_universal_compact_hudson_b
    {G Gss M : Type*} [Group G] [TopologicalSpace G]
    [Group Gss] [TopologicalSpace Gss] [MeasurableSpace Gss]
    [TopologicalSpace M] [MeasurableSpace M] [MulAction G M]
    {d : ℕ} (hd : 2 ≤ d) (π : UnitaryRep G d)
    (S : SemisimpleCoverData G Gss d π)
    (K : GeneralSWKernel G M d π)
    (ψ : EuclideanSpace ℂ (Fin d)) (hψ : ‖ψ‖ = 1) :
    sInf (Set.range fun x : M => (expectVal (K.Δ x) ψ).re) < 0 := by
  sorry

end HudsonChallenge
