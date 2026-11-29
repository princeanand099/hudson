/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import ChallengeDefs
import Hudson.Basic
import Hudson.RotHelpers
import Hudson.ZeroLocus
import Hudson.CompactLie
import Hudson.SU2Group
import Hudson.HarmonicBounds
import Hudson.PiRotation
import Hudson.SphereIntegral
import Hudson.Spin1Minimality
import Hudson.Kernels
import Hudson.Legendre
import Hudson.SphericalNikolskii
import Hudson.SphereHarmonicLaplacian
import Hudson.ZeroLocusSphereSteps
import Hudson.ZeroLocusSphere
import Hudson.KernelsPoly
import Hudson.KernelsTensors
import Hudson.KernelsSWProof
import Hudson.KernelsProp22
import Hudson.KernelsExhaustive
import Hudson.PiRotationOrthog
import Hudson.SphericalHudson
import Hudson.Quantitative
import Hudson.Spin1NormalForm
import Hudson.Spin1Theorem
import Hudson.Example41Spin1
import Hudson.SanityChecks

/-!
# Hudson — Complete Lean 4 Formalization of *Hudson's Theorem on Compact Phase Spaces*

Root aggregator importing `ChallengeDefs` and all proof modules covering all 17 locked
theorems, propositions, lemmas, corollaries, and examples, plus the exhaustiveness remark
(p. 7), the spin-1 coherent-state minimum of Example 4.1 (p. 13), and concrete `SU(2)`/`S²`
non-vacuity witnesses.
-/
