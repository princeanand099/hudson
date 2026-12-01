/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Mathlib

/-!
# Challenge Definitions for *Hudson's Theorem on Compact Phase Spaces*

This file defines all mathematical objects, constants, and predicates needed to state
every theorem, lemma, proposition, and corollary of *Hudson's Theorem on Compact Phase Spaces*
(Prince Anand, November 2026) using only Lean core and Mathlib.
-/

open scoped Matrix ComplexConjugate BigOperators ComplexOrder
open scoped Matrix.Norms.L2Operator

namespace Hudson

/-! ### 1. Euclidean 3-Space, the Unit Two-Sphere `S²`, and Spherical Integration -/

/-- Three-dimensional Euclidean space `ℝ³`. -/
abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

/-- The unit two-sphere `S² = {n ∈ ℝ³ : ‖n‖ = 1}`. -/
abbrev Sphere2 := { n : Vec3 // ‖n‖ = 1 }

/-- Helper constructor for `Vec3` from three real coordinates. -/
noncomputable def mkVec3 (x y z : ℝ) : Vec3 :=
  WithLp.toLp 2 (![x, y, z] : Fin 3 → ℝ)

/-- Standard cross product on `ℝ³`. -/
noncomputable def cross3 (u v : Vec3) : Vec3 :=
  mkVec3 (u 1 * v 2 - u 2 * v 1)
         (u 2 * v 0 - u 0 * v 2)
         (u 0 * v 1 - u 1 * v 0)

/-- Standard dot product on `ℝ³`. -/
noncomputable def dot3 (u v : Vec3) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

lemma norm_sq_vec3 (v : Vec3) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]

/-- Spherical coordinate map `(u, φ) ↦ (√(1-u²) cos φ, √(1-u²) sin φ, u)` with `u` clamped
to `[-1, 1]` so the output always lies on `S²`. -/
noncomputable def spherePtVec (u φ : ℝ) : Vec3 :=
  let u' := max (-1 : ℝ) (min 1 u)
  mkVec3 (Real.sqrt (1 - u' ^ 2) * Real.cos φ)
         (Real.sqrt (1 - u' ^ 2) * Real.sin φ)
         u'

lemma norm_spherePtVec (u φ : ℝ) : ‖spherePtVec u φ‖ = 1 := by
  have hnorm_nonneg : 0 ≤ ‖spherePtVec u φ‖ := norm_nonneg _
  have hsq : ‖spherePtVec u φ‖ ^ 2 = 1 := by
    rw [norm_sq_vec3]
    set u' : ℝ := max (-1 : ℝ) (min 1 u)
    have hu1 : -1 ≤ u' := le_max_left _ _
    have hu2 : u' ≤ 1 := max_le (by norm_num) (min_le_left _ _)
    have h1mu : 0 ≤ 1 - u' ^ 2 := by nlinarith
    have h0 : (spherePtVec u φ) 0 = Real.sqrt (1 - u' ^ 2) * Real.cos φ := rfl
    have h1 : (spherePtVec u φ) 1 = Real.sqrt (1 - u' ^ 2) * Real.sin φ := rfl
    have h2 : (spherePtVec u φ) 2 = u' := rfl
    rw [h0, h1, h2]
    calc
      (Real.sqrt (1 - u' ^ 2) * Real.cos φ) ^ 2 +
          (Real.sqrt (1 - u' ^ 2) * Real.sin φ) ^ 2 + u' ^ 2
        = Real.sqrt (1 - u' ^ 2) ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) + u' ^ 2 := by ring
      _ = (1 - u' ^ 2) * 1 + u' ^ 2 := by rw [Real.sq_sqrt h1mu, Real.cos_sq_add_sin_sq]
      _ = 1 := by ring
  nlinarith

/-- Point on `S²` in cylindrical/spherical coordinates `(u, φ) = (cos θ, φ)`. -/
noncomputable def spherePtS2 (u φ : ℝ) : Sphere2 :=
  ⟨spherePtVec u φ, norm_spherePtVec u φ⟩

/-- Rodrigues rotation of `n ∈ ℝ³` by angle `θ` about unit axis `a ∈ S²`:
`rot(a, θ)(n) = cos θ · n + sin θ · (a × n) + (1 - cos θ)(a · n) a`. -/
noncomputable def rodriguesVec (a : Sphere2) (θ : ℝ) (n : Vec3) : Vec3 :=
  Real.cos θ • n + Real.sin θ • cross3 a.1 n + ((1 - Real.cos θ) * dot3 a.1 n) • a.1

lemma norm_rodriguesVec (a : Sphere2) (θ : ℝ) (n : Sphere2) :
    ‖rodriguesVec a θ n.1‖ = 1 := by
  have hnonneg : 0 ≤ ‖rodriguesVec a θ n.1‖ := norm_nonneg _
  have ha : a.1 0 ^ 2 + a.1 1 ^ 2 + a.1 2 ^ 2 = 1 := by
    have := norm_sq_vec3 a.1
    rw [a.2, one_pow] at this
    exact this.symm
  have hn : n.1 0 ^ 2 + n.1 1 ^ 2 + n.1 2 ^ 2 = 1 := by
    have := norm_sq_vec3 n.1
    rw [n.2, one_pow] at this
    exact this.symm
  have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hsq : ‖rodriguesVec a θ n.1‖ ^ 2 = 1 := by
    rw [norm_sq_vec3]
    simp only [rodriguesVec, cross3, dot3, mkVec3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    change
      (Real.cos θ * n.1 0 + Real.sin θ * (a.1 1 * n.1 2 - a.1 2 * n.1 1) +
          (1 - Real.cos θ) * (a.1 0 * n.1 0 + a.1 1 * n.1 1 + a.1 2 * n.1 2) * a.1 0) ^ 2 +
      (Real.cos θ * n.1 1 + Real.sin θ * (a.1 2 * n.1 0 - a.1 0 * n.1 2) +
          (1 - Real.cos θ) * (a.1 0 * n.1 0 + a.1 1 * n.1 1 + a.1 2 * n.1 2) * a.1 1) ^ 2 +
      (Real.cos θ * n.1 2 + Real.sin θ * (a.1 0 * n.1 1 - a.1 1 * n.1 0) +
          (1 - Real.cos θ) * (a.1 0 * n.1 0 + a.1 1 * n.1 1 + a.1 2 * n.1 2) * a.1 2) ^ 2 = 1
    have hring :
        (Real.cos θ * n.1 0 + Real.sin θ * (a.1 1 * n.1 2 - a.1 2 * n.1 1) +
            (1 - Real.cos θ) * (a.1 0 * n.1 0 + a.1 1 * n.1 1 + a.1 2 * n.1 2) * a.1 0) ^ 2 +
        (Real.cos θ * n.1 1 + Real.sin θ * (a.1 2 * n.1 0 - a.1 0 * n.1 2) +
            (1 - Real.cos θ) * (a.1 0 * n.1 0 + a.1 1 * n.1 1 + a.1 2 * n.1 2) * a.1 1) ^ 2 +
        (Real.cos θ * n.1 2 + Real.sin θ * (a.1 0 * n.1 1 - a.1 1 * n.1 0) +
            (1 - Real.cos θ) * (a.1 0 * n.1 0 + a.1 1 * n.1 1 + a.1 2 * n.1 2) * a.1 2) ^ 2 =
        (Real.cos θ ^ 2 + Real.sin θ ^ 2 * (a.1 0 ^ 2 + a.1 1 ^ 2 + a.1 2 ^ 2)) *
          (n.1 0 ^ 2 + n.1 1 ^ 2 + n.1 2 ^ 2) +
        ((1 - Real.cos θ) ^ 2 * (a.1 0 ^ 2 + a.1 1 ^ 2 + a.1 2 ^ 2) +
          2 * Real.cos θ * (1 - Real.cos θ) - Real.sin θ ^ 2) *
          (a.1 0 * n.1 0 + a.1 1 * n.1 1 + a.1 2 * n.1 2) ^ 2 := by ring
    rw [hring, ha, hn]
    have h2 :
        (1 - Real.cos θ) ^ 2 * 1 + 2 * Real.cos θ * (1 - Real.cos θ) - Real.sin θ ^ 2 =
        1 - (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
    rw [h2, hsc]
    calc
      (Real.cos θ ^ 2 + Real.sin θ ^ 2 * 1) * 1 +
          (1 - 1) * (a.1 0 * n.1 0 + a.1 1 * n.1 1 + a.1 2 * n.1 2) ^ 2
        = Real.cos θ ^ 2 + Real.sin θ ^ 2 := by ring
      _ = 1 := hsc
  nlinarith

/-- Rodrigues rotation acting on `S²`. -/
noncomputable def rodriguesS2 (a : Sphere2) (θ : ℝ) (n : Sphere2) : Sphere2 :=
  ⟨rodriguesVec a θ n.1, norm_rodriguesVec a θ n⟩

/-- Normalized surface integral `∫_{S²} F(n) dΩ(n) / (4π)` for real-valued `F`. -/
noncomputable def sphereNormIntegral (F : Sphere2 → ℝ) : ℝ :=
  (1 / (4 * Real.pi)) *
    ∫ u in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), F (spherePtS2 u φ)

/-- Phase-space integral `∫_{S²} F(n) dμ(n)` with `dμ(n) = ((2j+1)/(4π)) dΩ(n)`,
where `twoJ = 2j`, for real-valued `F`. -/
noncomputable def sphereMuIntegral (twoJ : ℕ) (F : Sphere2 → ℝ) : ℝ :=
  ((twoJ : ℝ) + 1) * sphereNormIntegral F

/-- Phase-space integral `∫_{S²} F(n) dμ(n)` for complex-valued `F`. -/
noncomputable def sphereMuIntegralC (twoJ : ℕ) (F : Sphere2 → ℂ) : ℂ :=
  ((twoJ : ℂ) + 1) * ((1 / (4 * (Real.pi : ℂ))) *
    ∫ u in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), F (spherePtS2 u φ))

/-- A right-handed orthonormal basis `(e₁, e₂, n₀)` of `ℝ³`. -/
def IsRightHandedONB (e1 e2 n0 : Vec3) : Prop :=
  ‖e1‖ = 1 ∧ ‖e2‖ = 1 ∧ ‖n0‖ = 1 ∧
  dot3 e1 e2 = 0 ∧ dot3 e1 n0 = 0 ∧ dot3 e2 n0 = 0 ∧
  cross3 e1 e2 = n0

/-! ### 2. Spin-`j` Hilbert Space `ℋ_j`, Generators `J`, and Rotations -/

/-- The spin-`j` Hilbert space `ℋ_j ≅ ℂ^{2j+1}`, parametrized by `twoJ = 2j ∈ ℕ⁺`. -/
abbrev SpinHilbert (twoJ : ℕ) := EuclideanSpace ℂ (Fin (twoJ + 1))

/-- Linear operators `ℒ(ℋ_j)` represented as `(2j+1) × (2j+1)` complex matrices in the
standard Dicke basis `{|j, m⟩ : m = -j, -j+1, ..., j}` (indexed by `k = m + j`). -/
abbrev SpinOp (twoJ : ℕ) := Matrix (Fin (twoJ + 1)) (Fin (twoJ + 1)) ℂ

/-- Magnetic quantum number `m(k) = k - j = k - twoJ/2` for basis index `k : Fin (twoJ + 1)`. -/
noncomputable def spinM (twoJ : ℕ) (k : Fin (twoJ + 1)) : ℝ :=
  (k : ℝ) - (twoJ : ℝ) / 2

/-- Standard Dicke basis vector `|j, m⟩` at index `k : Fin (twoJ + 1)`. -/
noncomputable def dickeBasis (twoJ : ℕ) (k : Fin (twoJ + 1)) : SpinHilbert twoJ :=
  WithLp.toLp 2 (fun i => if i = k then (1 : ℂ) else 0)

/-- Expectation value `⟨ψ|A|ψ⟩ = ∑_{r,c} conj(ψ_r) A_{r,c} ψ_c`. -/
def expectVal {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (ψ : EuclideanSpace ℂ (Fin d)) : ℂ :=
  ∑ r, ∑ c, star (ψ r) * A r c * ψ c

/-- Rank-one projector `|ψ⟩⟨ψ|`. -/
def rankOneProj {d : ℕ} (ψ : EuclideanSpace ℂ (Fin d)) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun r c => ψ r * star (ψ c)

/-- Spin generator `J_z` in the standard Dicke basis: `J_z |j, m⟩ = m |j, m⟩`. -/
noncomputable def spinJz (twoJ : ℕ) : SpinOp twoJ :=
  Matrix.diagonal (fun k => (spinM twoJ k : ℂ))

/-- Raising operator `J_+`: `J_+ |j, m⟩ = √((j - m)(j + m + 1)) |j, m + 1⟩`. -/
noncomputable def spinJp (twoJ : ℕ) : SpinOp twoJ :=
  Matrix.of fun r c =>
    if r.val = c.val + 1 then
      (Real.sqrt (((twoJ - c.val) * (c.val + 1) : ℕ) : ℝ) : ℂ)
    else 0

/-- Lowering operator `J_- = (J_+)†`. -/
noncomputable def spinJm (twoJ : ℕ) : SpinOp twoJ :=
  (spinJp twoJ)ᴴ

/-- Spin generator `J_x = (J_+ + J_-)/2`. -/
noncomputable def spinJx (twoJ : ℕ) : SpinOp twoJ :=
  (1 / 2 : ℂ) • (spinJp twoJ + spinJm twoJ)

/-- Spin generator `J_y = (J_+ - J_-)/(2i)`. -/
noncomputable def spinJy (twoJ : ℕ) : SpinOp twoJ :=
  (-Complex.I / 2) • (spinJp twoJ - spinJm twoJ)

/-- Directional spin operator `a · J = a_x J_x + a_y J_y + a_z J_z`. -/
noncomputable def spinDotJ (twoJ : ℕ) (a : Vec3) : SpinOp twoJ :=
  (a 0 : ℂ) • spinJx twoJ + (a 1 : ℂ) • spinJy twoJ + (a 2 : ℂ) • spinJz twoJ

/-- Unitary spin rotation `e^{-i θ (a · J)}`. -/
noncomputable def spinRot (twoJ : ℕ) (a : Vec3) (θ : ℝ) : SpinOp twoJ :=
  NormedSpace.exp ((-Complex.I * (θ : ℂ)) • spinDotJ twoJ a)

/-- Unitary π-rotation `R_a(π) = e^{-i π (a · J)}` about unit axis `a ∈ S²`. -/
noncomputable def spinPiRot (twoJ : ℕ) (a : Sphere2) : SpinOp twoJ :=
  spinRot twoJ a.1 Real.pi

/-- Predicate characterizing the rank-one Dicke projector `P = |j, 0; n₀⟩⟨j, 0; n₀|`
for integer spin `j ≥ 1` (`twoJ = 2j`): the unique Hermitian rank-one projection onto
the `0`-eigenspace of `n₀ · J`. -/
def IsDickeZeroProj (j : ℕ) (n0 : Sphere2) (P : SpinOp (2 * j)) : Prop :=
  P.IsHermitian ∧ P * P = P ∧ P.trace = 1 ∧ spinDotJ (2 * j) n0.1 * P = 0

/-! ### 3. Spherical Polynomials, Stratonovich–Weyl Kernels, and Wigner Negativity -/

/-- The space `𝒫_M(S²)` of spherical polynomials of degree at most `M`: restrictions to `S²`
of algebraic polynomials on `ℝ³` of total degree at most `M`. -/
def IsSphericalPoly (M : ℕ) (F : Sphere2 → ℂ) : Prop :=
  ∃ P : MvPolynomial (Fin 3) ℂ,
    P.totalDegree ≤ M ∧ ∀ n : Sphere2, F n = MvPolynomial.eval (fun i => (n.1 i : ℂ)) P

/-- Complex spherical Wigner function `W_A(n) := Tr(A Δ(n))`. -/
def wignerFn {twoJ : ℕ} (Δ : Sphere2 → SpinOp twoJ) (A : SpinOp twoJ) (n : Sphere2) : ℂ :=
  (A * Δ n).trace

/-- Real-valued spherical Wigner function `W_ψ(n) := Re ⟨ψ|Δ(n)|ψ⟩` of a pure state `|ψ⟩`. -/
def wignerPureReal {twoJ : ℕ} (Δ : Sphere2 → SpinOp twoJ)
    (ψ : SpinHilbert twoJ) (n : Sphere2) : ℝ :=
  (expectVal (Δ n) ψ).re

/-- Real-valued spherical Wigner function `W_ρ(n) := Re Tr(ρ Δ(n))` of a mixed state `ρ`. -/
def wignerMixedReal {twoJ : ℕ} (Δ : Sphere2 → SpinOp twoJ)
    (ρ : SpinOp twoJ) (n : Sphere2) : ℝ :=
  (wignerFn Δ ρ n).re

/-- Integrated spherical Wigner negativity `𝒩(ψ) = ∫_{S²} max(-W_ψ(n), 0) dμ(n)`. -/
noncomputable def wignerNegativity {twoJ : ℕ} (Δ : Sphere2 → SpinOp twoJ)
    (ψ : SpinHilbert twoJ) : ℝ :=
  sphereMuIntegral twoJ (fun n => max (-wignerPureReal Δ ψ n) 0)

/-- Sign vector `ϵ = (1, ϵ₁, ..., ϵ_{2j}) ∈ {1} × {±1}^{2j}` indexing the `2^{2j}`
`SU(2)`-covariant self-dual Stratonovich–Weyl kernels. -/
abbrev SignVector (twoJ : ℕ) :=
  { ε : Fin (twoJ + 1) → ℝ // ε 0 = 1 ∧ ∀ l, ε l = 1 ∨ ε l = -1 }

/-- Axiomatic characterization of an `SU(2)`-covariant self-dual Stratonovich–Weyl kernel
`Δ : S² → ℒ_sa(ℋ_j)` (Proposition 2.2(i)–(v) and Remark p. 7). -/
structure IsSphericalSWKernel (twoJ : ℕ) (Δ : Sphere2 → SpinOp twoJ) : Prop where
  hermitian : ∀ n : Sphere2, (Δ n).IsHermitian
  trace_one : ∀ n : Sphere2, (Δ n).trace = 1
  resolution : ∀ r c : Fin (twoJ + 1),
    sphereMuIntegralC twoJ (fun n => Δ n r c) = (1 : SpinOp twoJ) r c
  covariant : ∀ (a : Sphere2) (θ : ℝ) (n : Sphere2),
    spinRot twoJ a.1 θ * Δ n * (spinRot twoJ a.1 θ)ᴴ = Δ (rodriguesS2 a θ n)
  tracial : ∀ A B : SpinOp twoJ,
    sphereMuIntegralC twoJ (fun n => wignerFn Δ A n * wignerFn Δ B n) = (A * B).trace
  sq_trace : ∀ n : Sphere2, (Δ n * Δ n).trace = ((twoJ : ℂ) + 1)
  poly_deg : ∀ A : SpinOp twoJ, IsSphericalPoly twoJ (wignerFn Δ A)

/-- Density operator on `ℋ_j`: positive semidefinite (hence Hermitian) with unit trace. -/
def IsDensityOp {twoJ : ℕ} (ρ : SpinOp twoJ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- Largest eigenvalue `λ_max(ρ)` of a density operator `ρ` on `ℋ_j`. -/
noncomputable def maxEigenvalue {twoJ : ℕ} (ρ : SpinOp twoJ) (hρ : IsDensityOp ρ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty hρ.1.isHermitian.eigenvalues

/-- Explicit `j = 1/2` self-dual Stratonovich–Weyl kernels `Δ_{1/2}^{(±)}(n) = (1/2) I₂ ± √3 (n · J)`. -/
noncomputable def spinHalfKernel (s : ℝ) (n : Sphere2) : SpinOp 1 :=
  (1 / 2 : ℂ) • (1 : SpinOp 1) + ((s * Real.sqrt 3 : ℝ) : ℂ) • spinDotJ 1 n.1

/-- Explicit canonical spin-1 Stratonovich–Weyl kernel
`Δ₁(n) = ((1 - √10)/3) I₃ + (1/√2)(n · J) + (√10/2)(n · J)²`
(matching Definition 2.1 with `ϵ = (+1, +1, +1)`, Eq. (2.8), and Lemma 6.1). -/
noncomputable def canonicalSpin1Kernel (n : Sphere2) : SpinOp 2 :=
  (((1 - Real.sqrt 10) / 3 : ℝ) : ℂ) • (1 : SpinOp 2) +
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • spinDotJ 2 n.1 +
  ((Real.sqrt 10 / 2 : ℝ) : ℂ) • (spinDotJ 2 n.1 * spinDotJ 2 n.1)

/-- Quantitative integrated negativity lower bound from Theorem 1.2, Eq. (1.2):
`√(2j+1) / (4 (4j+1)²) · 2^{-8j}` with `twoJ = 2j`. -/
noncomputable def negativityLB (twoJ : ℕ) : ℝ :=
  (Real.sqrt ((twoJ : ℝ) + 1) / (4 * (2 * (twoJ : ℝ) + 1) ^ 2)) *
    (2 : ℝ) ^ (-(4 * (twoJ : ℤ)))

/-- Quantitative pointwise minimum lower bound from Theorem 1.2, Eq. (1.3):
`1 / (4 √(2j+1) (4j+1)²) · 2^{-8j}` with `twoJ = 2j`. -/
noncomputable def pointwiseNegLB (twoJ : ℕ) : ℝ :=
  (1 / (4 * Real.sqrt ((twoJ : ℝ) + 1) * (2 * (twoJ : ℝ) + 1) ^ 2)) *
    (2 : ℝ) ^ (-(4 * (twoJ : ℤ)))

/-- Mixed-state threshold parameter `ε_j = 1 / (1 + 4(2j+1)(4j+1)² 2^{8j})` from Corollary 5.3, Eq. (5.7). -/
noncomputable def epsJ (twoJ : ℕ) : ℝ :=
  1 / (1 + 4 * ((twoJ : ℝ) + 1) * (2 * (twoJ : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (4 * twoJ))

/-! ### 4. Section 3 & Section 5 Auxiliary Definitions -/

/-- Primitive Riemannian calculus interface for the Laplace–Beltrami operator
`Δ_M = div_M ∘ ∇_M` on a closed, connected, simply connected smooth Riemannian manifold
`(M, g)` (Lemma 3.1). Records only standard manifold topology/measure properties and
primitive differential-operator calculus rules (local smooth composition, product/chain rules,
Green's divergence theorem `∫ div_M(w ∇_M α) = 0`, and constancy of functions with zero
gradient). Smooth polar decomposition, the polar Laplace–Beltrami formula, Eq. (3.1)
(`div_M(r² ∇_M α) = 0`), and `∫ r² |∇_M α|² = 0` are all proved in `Hudson/ZeroLocus.lean`. -/
structure ClosedRiemannianLaplacian (M : Type*) [TopologicalSpace M] [MeasurableSpace M] where
  compact : CompactSpace M
  t2 : T2Space M
  connected : ConnectedSpace M
  simplyConnected : SimplyConnectedSpace M
  locallyPathConnected : LocallyPathConnectedSpace M
  borel : BorelSpace M
  vol : MeasureTheory.Measure M
  vol_pos : MeasureTheory.Measure.IsOpenPosMeasure vol
  vol_finite : MeasureTheory.IsFiniteMeasure vol
  isSmoothR : (M → ℝ) → Prop
  isSmoothC : (M → ℂ) → Prop
  smoothR_continuous : ∀ {f}, isSmoothR f → Continuous f
  smoothC_continuous : ∀ {f}, isSmoothC f → Continuous f
  isSmoothR_mul : ∀ {u v}, isSmoothR u → isSmoothR v → isSmoothR (fun p => u p * v p)
  laplacian : (M → ℂ) → (M → ℂ)
  laplacianR : (M → ℝ) → (M → ℝ)
  /-- Riemannian gradient inner product `g(∇_M u, ∇_M v)`. -/
  gradInner : (M → ℝ) → (M → ℝ) → (M → ℝ)
  gradInner_nonneg : ∀ α p, 0 ≤ gradInner α α p
  gradInner_continuous : ∀ {u v}, isSmoothR u → isSmoothR v → Continuous (gradInner u v)
  /-- Leibniz rule for the Riemannian gradient: `g(∇(uv), ∇w) = u g(∇v, ∇w) + v g(∇u, ∇w)`. -/
  gradInner_mul_left : ∀ {u v w : M → ℝ}, isSmoothR u → isSmoothR v → isSmoothR w →
    ∀ p, gradInner (fun q => u q * v q) w p = u p * gradInner v w p + v p * gradInner u w p
  /-- Real and imaginary parts of a smooth complex function are smooth. -/
  isSmoothC_re : ∀ {f : M → ℂ}, isSmoothC f → isSmoothR (fun p => (f p).re)
  isSmoothC_im : ∀ {f : M → ℂ}, isSmoothC f → isSmoothR (fun p => (f p).im)
  /-- Local smooth composition: if `u` agrees locally near every point with a `C²` function
  of two smooth real functions `(g₁, g₂)` on an open set `S ⊆ ℝ × ℝ`, then `u` is smooth. -/
  isSmoothR_of_local_comp₂ : ∀ {u : M → ℝ},
    (∀ p0 : M, ∃ U : Set M, IsOpen U ∧ p0 ∈ U ∧
      ∃ (g₁ g₂ : M → ℝ) (φ : ℝ × ℝ → ℝ) (S : Set (ℝ × ℝ)),
        isSmoothR g₁ ∧ isSmoothR g₂ ∧ IsOpen S ∧ ContDiffOn ℝ 2 φ S ∧
        (∀ p ∈ U, (g₁ p, g₂ p) ∈ S) ∧ (∀ p ∈ U, u p = φ (g₁ p, g₂ p))) →
    isSmoothR u
  /-- Complex linearity of the Laplace–Beltrami operator: `Δ_M f = Δ_M (Re f) + i Δ_M (Im f)`. -/
  laplacian_re_im : ∀ {f : M → ℂ}, isSmoothC f → ∀ p,
    laplacian f p = (laplacianR (fun q => (f q).re) p : ℂ) +
      Complex.I * (laplacianR (fun q => (f q).im) p : ℂ)
  /-- Product rule for the Laplace–Beltrami operator:
  `Δ_M(u v) = u Δ_M v + v Δ_M u + 2 g(∇_M u, ∇_M v)`. -/
  laplacianR_mul : ∀ {u v : M → ℝ}, isSmoothR u → isSmoothR v → ∀ p,
    laplacianR (fun q => u q * v q) p =
      u p * laplacianR v p + v p * laplacianR u p + 2 * gradInner u v p
  /-- Chain rule for `Δ_M` and `∇_M` on `cos ∘ α` and `sin ∘ α`. -/
  laplacianR_comp_cos : ∀ {α : M → ℝ}, isSmoothR α → ∀ p,
    laplacianR (fun q => Real.cos (α q)) p =
      -Real.sin (α p) * laplacianR α p - Real.cos (α p) * gradInner α α p
  laplacianR_comp_sin : ∀ {α : M → ℝ}, isSmoothR α → ∀ p,
    laplacianR (fun q => Real.sin (α q)) p =
      Real.cos (α p) * laplacianR α p - Real.sin (α p) * gradInner α α p
  gradInner_comp_cos : ∀ {u α : M → ℝ}, isSmoothR u → isSmoothR α → ∀ p,
    gradInner u (fun q => Real.cos (α q)) p = -Real.sin (α p) * gradInner u α p
  gradInner_comp_sin : ∀ {u α : M → ℝ}, isSmoothR u → isSmoothR α → ∀ p,
    gradInner u (fun q => Real.sin (α q)) p = Real.cos (α p) * gradInner u α p
  /-- Divergence theorem on a closed manifold: `∫_M Δ_M f dvol = 0`. -/
  integral_laplacian_eq_zero : ∀ {f : M → ℂ},
    isSmoothC f → ∫ p, laplacian f p ∂vol = 0
  /-- Green's divergence theorem on a closed manifold:
  `∫_M div_M(w ∇_M α) dvol = ∫_M (w Δ_M α + g(∇_M w, ∇_M α)) dvol = 0`. -/
  div_mul_grad_integral_zero : ∀ {w α : M → ℝ},
    isSmoothR w → isSmoothR α →
    ∫ p, (w p * laplacianR α p + gradInner w α p) ∂vol = 0
  /-- On a connected Riemannian manifold, `|∇_M α|² ≡ 0` implies `α` is constant. -/
  const_of_gradNormSq_zero : ∀ {α : M → ℝ},
    isSmoothR α → (∀ p, gradInner α α p = 0) → ∃ α₀ : ℝ, ∀ p, α p = α₀

/-- Euclidean Laplacian `∂_x² P + ∂_y² P + ∂_z² P` on `ℂ[x, y, z]`. -/
noncomputable def mvLaplacian3 (P : MvPolynomial (Fin 3) ℂ) : MvPolynomial (Fin 3) ℂ :=
  MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 P) +
  MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 P) +
  MvPolynomial.pderiv 2 (MvPolynomial.pderiv 2 P)

/-- Trigonometric polynomial of degree at most `N`: `q(t) = ∑_{m=-N}^{N} c_m e^{i m t}`. -/
def IsTrigPoly (N : ℕ) (q : ℝ → ℂ) : Prop :=
  ∃ c : ℤ → ℂ, ∀ t : ℝ,
    q t = ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), c m * Complex.exp (Complex.I * (m : ℂ) * (t : ℂ))

/-! ### 5. Section 6 Spin-1 Definitions -/

/-- Spin-1 normal-form state `|ψ_α⟩ = cos α |1, 1⟩ + sin α |1, -1⟩` (Eq. (6.1)).
In `Fin 3` indexing: `0 ↦ m = -1`, `1 ↦ m = 0`, `2 ↦ m = +1`. -/
noncomputable def psiAlpha (α : ℝ) : SpinHilbert 2 :=
  (Real.cos α : ℂ) • dickeBasis 2 2 + (Real.sin α : ℂ) • dickeBasis 2 0

/-- Constants `a₀ = √10/4`, `b₀ = 1/√2`, `c₀ = (4 - √10)/12` from Eq. (6.4). -/
noncomputable def spin1_a0 : ℝ := Real.sqrt 10 / 4
noncomputable def spin1_b0 : ℝ := 1 / Real.sqrt 2
noncomputable def spin1_c0 : ℝ := (4 - Real.sqrt 10) / 12

/-- Zonal part `A_s(u) = a₀ u² + b₀ √(1 - s²) u + c₀` from Eq. (6.3). -/
noncomputable def spin1A (s u : ℝ) : ℝ :=
  spin1_a0 * u ^ 2 + spin1_b0 * Real.sqrt (1 - s ^ 2) * u + spin1_c0

/-- Azimuthal amplitude `B_s(u) = a₀ s (1 - u²)` from Eq. (6.3). -/
noncomputable def spin1B (s u : ℝ) : ℝ :=
  spin1_a0 * s * (1 - u ^ 2)

/-- Azimuthal negativity functional `Φ(A, B) = (1/(2π)) ∫_0^{2π} max(-A - B cos(2φ), 0) dφ`
from Eq. (6.6). -/
noncomputable def phiAzimuthal (A B : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi), max (-A - B * Real.cos (2 * φ)) 0

/-- Spin-1 coherent state predicate: unit vector `|ψ⟩ ∈ ℋ₁` that is a `+1`-eigenstate of
`n · J` for some `n ∈ S²` (equivalently, in the `SU(2)`-orbit of `|1, 1⟩` up to global phase). -/
def IsSpin1Coherent (ψ : SpinHilbert 2) : Prop :=
  ‖ψ‖ = 1 ∧ ∃ n : Sphere2, ∀ r : Fin 3, ∑ c : Fin 3, spinDotJ 2 n.1 r c * ψ c = ψ r

/-- Two spin-1 unit vectors are `SU(2)`-equivalent up to a global phase if one is mapped to
the other by a finite product of `SU(2)` rotations and a unit-modulus phase `e^{iγ}`. -/
def IsSU2EquivSpin1 (ψ φ : SpinHilbert 2) : Prop :=
  ∃ (U : SpinOp 2) (γ : ℝ),
    (∃ (a1 a2 a3 : Sphere2) (θ1 θ2 θ3 : ℝ),
      U = spinRot 2 a1.1 θ1 * spinRot 2 a2.1 θ2 * spinRot 2 a3.1 θ3) ∧
    ∀ r : Fin 3, Complex.exp (Complex.I * (γ : ℂ)) * (∑ c : Fin 3, U r c * ψ c) = φ r

/-- Exact spin-1 coherent-state negativity value `(2/5) ((4 - √10)/3)^{3/2}` from Eq. (1.4). -/
noncomputable def spin1MinNegativity : ℝ :=
  (2 / 5 : ℝ) * ((4 - Real.sqrt 10) / 3) ^ ((3 : ℝ) / 2)

/-! ### 6. Section 7 Compact Lie Group and Homogeneous Phase-Space Definitions -/

/-- A unitary representation `π : G → U(ℂ^d)` of a group `G`. -/
structure UnitaryRep (G : Type*) [Group G] (d : ℕ) where
  toFun : G → Matrix (Fin d) (Fin d) ℂ
  map_one' : toFun 1 = 1
  map_mul' : ∀ g h, toFun (g * h) = toFun g * toFun h
  unitary' : ∀ g, toFun g * (toFun g)ᴴ = 1 ∧ (toFun g)ᴴ * toFun g = 1

/-- Irreducibility of a unitary representation `π : G → U(ℂ^d)`: no nontrivial proper
`G`-invariant subspace of `ℂ^d`. -/
def IsIrreducibleRep {G : Type*} [Group G] {d : ℕ} (π : UnitaryRep G d) : Prop :=
  ∀ S : Submodule ℂ (EuclideanSpace ℂ (Fin d)),
    (∀ (g : G) (v : EuclideanSpace ℂ (Fin d)),
      v ∈ S → WithLp.toLp 2 (fun r => ∑ c, π.toFun g r c * v c) ∈ S) →
    S = ⊥ ∨ S = ⊤

/-- Primitive Lie-theoretic cover data for the universal cover `p : Gss → [G, G] ⊂ G` of the
commutator subgroup of a compact connected Lie group `G` (Section 7.1): records Weyl's
compact simply connected cover Laplacian `lap`, the Levi-type decomposition `G = Z(G) · p(Gss)`,
one-parameter subgroups `expMap k t` with Lie-algebra derivatives `gen k = dπ̃(X_k)`,
orthogonal Adjoint covariance `adMat`, and the bi-invariant Laplacian formula
`Δ_{Gss} f = ∑_k (d²/dt²)|₀ f(h exp(t X_k))`. Irreducibility and nontriviality of `π̃`
(Lemma 7.1(i)), skew-Hermiticity of `gen k`, Casimir commutation, and the matrix-coefficient
Casimir identity `Δ_{Gss} f_ψ = ⟨ψ|π̃(·) ∑ gen_k²|ψ⟩` are all proved in `Hudson/CompactLie.lean`. -/
structure SemisimpleCoverData (G Gss : Type*) [Group G] [TopologicalSpace G]
    [Group Gss] [TopologicalSpace Gss] [MeasurableSpace Gss]
    (d : ℕ) (π : UnitaryRep G d) where
  lap : ClosedRiemannianLaplacian Gss
  pi_irred : IsIrreducibleRep π
  p : Gss →* G
  p_mem_commutator : ∀ h : Gss, p h ∈ commutator G
  /-- Compact connected Lie group structure theorem: `G = Z(G)₀ · [G, G]` with `p : Gss ↠ [G, G]`. -/
  decomp_center_cover : ∀ g : G, ∃ (z : G) (h : Gss), z ∈ Subgroup.center G ∧ g = z * p h
  dimLie : ℕ
  /-- One-parameter subgroups `t ↦ exp(t X_k)` along a Killing-orthonormal basis of `𝔤_ss`. -/
  expMap : Fin dimLie → ℝ → Gss
  expMap_zero : ∀ k, expMap k 0 = 1
  /-- One-parameter subgroup homomorphism law: `exp((s + t) X_k) = exp(s X_k) exp(t X_k)`. -/
  expMap_add : ∀ (k : Fin dimLie) (s t : ℝ), expMap k (s + t) = expMap k s * expMap k t
  /-- Derived Lie-algebra operators `dπ̃(X_k)`. -/
  gen : Fin dimLie → Matrix (Fin d) (Fin d) ℂ
  hasDerivAt_piTilde_expMap : ∀ k : Fin dimLie,
    HasDerivAt (fun t : ℝ => π.toFun (p (expMap k t))) (gen k) 0
  /-- Orthogonal Adjoint representation matrix in the Killing-orthonormal basis. -/
  adMat : Gss → Matrix (Fin dimLie) (Fin dimLie) ℝ
  adMat_orth : ∀ h : Gss, (adMat h)ᵀ * adMat h = 1
  ad_conj : ∀ (h : Gss) (k : Fin dimLie),
    π.toFun (p h) * gen k * (π.toFun (p h))ᴴ = ∑ l : Fin dimLie, (adMat h l k : ℂ) • gen l
  matrix_coeff_smooth : ∀ ψ : EuclideanSpace ℂ (Fin d),
    lap.isSmoothC (fun h => expectVal (π.toFun (p h)) ψ)
  /-- Bi-invariant Laplace–Beltrami formula on `Gss`: for any smooth `f : Gss → ℂ`,
  `(Δ_{Gss} f)(h) = ∑_k (d²/dt²)|_{t=0} f(h exp(t X_k))`. -/
  laplacian_eq_sum_secondDeriv : ∀ {f : Gss → ℂ} {d2 : Fin dimLie → Gss → ℂ},
    lap.isSmoothC f →
    (∀ (k : Fin dimLie) (h : Gss),
      HasDerivAt (fun t : ℝ => deriv (fun s : ℝ => f (h * expMap k s)) t) (d2 k h) 0) →
    ∀ h : Gss, lap.laplacian f h = ∑ k : Fin dimLie, d2 k h
  gen_zero_imp_trivial :
    (∀ k : Fin dimLie, gen k = 0) → ∀ h : Gss, π.toFun (p h) = 1

/-- Real-analytic `G`-covariant self-dual Stratonovich–Weyl kernel on a compact connected
real-analytic homogeneous phase space `M` (Section 7.2, properties (1)–(3) and real-analytic
chart atlas). The identity theorem on `M` is proved from the chart atlas in `Hudson/CompactLie.lean`. -/
structure GeneralSWKernel (G M : Type*) [Group G] [TopologicalSpace M] [MeasurableSpace M]
    [MulAction G M] (d : ℕ) (π : UnitaryRep G d) where
  compactM : CompactSpace M
  t2M : T2Space M
  connectedM : ConnectedSpace M
  borelM : BorelSpace M
  contAction : ∀ g : G, Continuous (fun x : M => g • x)
  mu : MeasureTheory.Measure M
  mu_openPos : MeasureTheory.Measure.IsOpenPosMeasure mu
  mu_finite : MeasureTheory.IsFiniteMeasure mu
  mu_total : mu Set.univ = ENNReal.ofReal (d : ℝ)
  Δ : M → Matrix (Fin d) (Fin d) ℂ
  continuous_Δ : ∀ r c : Fin d, Continuous (fun x => Δ x r c)
  hermitian : ∀ x : M, (Δ x).IsHermitian
  trace_one : ∀ x : M, (Δ x).trace = 1
  resolution : ∀ r c : Fin d, ∫ x, Δ x r c ∂mu = (1 : Matrix (Fin d) (Fin d) ℂ) r c
  covariant : ∀ (g : G) (x : M), π.toFun g * Δ x * (π.toFun g)ᴴ = Δ (g • x)
  tracial : ∀ A B : Matrix (Fin d) (Fin d) ℂ,
    ∫ x, (A * Δ x).trace * (B * Δ x).trace ∂mu = (A * B).trace
  /-- Real-analytic chart atlas around every point of `M` with preconnected coordinate domains,
  in which the entries of `Δ` are real-analytic. -/
  dimM : ℕ
  chart : M → OpenPartialHomeomorph M (Fin dimM → ℝ)
  mem_chart_source : ∀ x : M, x ∈ (chart x).source
  chart_target_preconnected : ∀ x : M, IsPreconnected (chart x).target
  Δ_analytic_in_chart : ∀ (x : M) (r c : Fin d),
    AnalyticOnNhd ℝ (fun y : Fin dimM → ℝ => Δ ((chart x).symm y) r c) (chart x).target

end Hudson
